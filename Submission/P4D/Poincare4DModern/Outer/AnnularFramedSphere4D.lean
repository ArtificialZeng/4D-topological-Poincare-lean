import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleDETInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Canonical Annular `C^∞` Normally Framed Immersed 2-Spheres (`AnnularCInfFramedSphere`)

This lightweight shared module provides the single canonical definition of
`AnnularCInfFramedSphere M K` used across BKKPR Chapter 20 Steps 1, 2, 3, 4, and 5:

- Unlike `CInfFramedSphere M K` (whose global `ContMDiff ∞` extension `extMap : Euc 3 × Euc 2 → M`
  is defined at `0 ∈ Euc 3`, forcing `[core] = 0 ∈ π₂(M)` — valid for chart-local Clifford duals,
  but **vacuous** for middle-level belt and attaching 2-spheres with `B_i · A_j ≠ 0`),
  `AnnularCInfFramedSphere M K` requires `ContMDiffOn ∞` ONLY on the open punctured neighborhood
  `annularSphereDomain = {x : Euc 3 | x ≠ 0} ×ˢ Set.univ` of `SphereS2 × ClosedD2`.
- Every smooth framed embedded 2-sphere `S² × D² ↪ M` in EVERY smooth 4-manifold `M` (including
  homologically nontrivial `{pt} × S²` and `S² × {pt}` in `S² × S²`, and `S² × {0}` in `S² × ℝ²`)
  unconditionally inhabits `AnnularCInfFramedSphere M K` via radial pullback `x ↦ ‖x‖⁻¹ • x`.
- Provides `CInfFramedSphere.toAnnular`, `isSmooth2DTrace_parallelPushoff`, `isSmooth2DTrace_core`,
  stereographic local core & framed maps (`annularLocalCoreMap4D` / `annularSphereLocalCoreMap4D`,
  `annularLocalFramedMap4D` / `annularSphereLocalFramedMap4D`), smooth diffeomorphism pushforward
  (`compDiffeo`, `compDiffeo_bijective_fderiv`), `annularRadialPullback`, and a concrete
  non-vacuity witness on a genuinely non-nullhomotopic 2-sphere `S² × {0} ⊂ S² × ℝ²`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — `AnnularCInfFramedSphere` & Local Stereographic Maps -/

/-- Open annular domain `({x : Euc 3 | x ≠ 0} ×ˢ Set.univ) ⊆ Euc 3 × Euc 2` containing
`SphereS2 × ClosedD2` and smoothly retracting onto `SphereS2 × Euc 2` via `(x, v) ↦ (‖x‖⁻¹ • x, v)`. -/
abbrev annularSphereDomain : Set (Euc 3 × Euc 2) :=
  {x : Euc 3 | x ≠ 0} ×ˢ Set.univ

lemma isOpen_annularSphereDomain : IsOpen annularSphereDomain :=
  isOpen_ne.prod isOpen_univ

lemma mem_annularSphereDomain_of_sphere (x : SphereS2) (v : Euc 2) :
    (x.1, v) ∈ annularSphereDomain := by
  refine ⟨fun h0 => ?_, trivial⟩
  dsimp at h0
  have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [h0, norm_zero] at h1
  norm_num at h1

/-- **Genuine `C^∞` Normally Framed Immersed 2-Sphere (`AnnularCInfFramedSphere M K`)**:
A `FramedImmersedSphere M K` witnessed by a map `extMap : Euc 3 × Euc 2 → M` that is `C^∞` on the
open annular domain `annularSphereDomain = ({x : Euc 3 | x ≠ 0} ×ˢ Set.univ)`.
Unlike `CInfFramedSphere`, this imposes **ZERO** nullhomotopy constraint on `core : S² → M` and
exists unconditionally for every smooth framed 2-sphere (including belt & attaching 2-spheres in
`S² × S²` and `M_{5/2}`)! -/
structure AnnularCInfFramedSphere (M : Type) [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (K : Set M) extends FramedImmersedSphere M K where
  extMap : Euc 3 × Euc 2 → M
  contMDiffOn_extMap :
    ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extMap annularSphereDomain
  extMap_eq : ∀ (x : SphereS2) (v : ClosedD2), extMap (x.1, v.1) = framing (x, v)

/-- Canonical coercion from any `CInfFramedSphere` to `AnnularCInfFramedSphere`. -/
def _root_.Poincare4DModern.Core.CInfFramedSphere.toAnnular {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) : AnnularCInfFramedSphere M K where
  toFramedImmersedSphere := g.toFramedImmersedSphere
  extMap := g.extMap
  contMDiffOn_extMap := g.contMDiff_extMap.contMDiffOn
  extMap_eq := g.extMap_eq

/-- Every parallel push-off (in particular `core`) of an `AnnularCInfFramedSphere` is an
`IsSmooth2DTrace` in `M`! -/
theorem AnnularCInfFramedSphere.isSmooth2DTrace_parallelPushoff {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (v : ClosedD2) :
    IsSmooth2DTrace (Set.range (g.parallelPushoff v)) := by
  let Fp : Euc 2 → M := fun u => g.extMap (sphereS2HemispherePlus u, v.1)
  let Fm : Euc 2 → M := fun u => g.extMap (sphereS2HemisphereMinus u, v.1)
  have hFp : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ Fp :=
    g.contMDiffOn_extMap.comp_contMDiff
      (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere
          ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩ v.1
  have hFm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ Fm :=
    g.contMDiffOn_extMap.comp_contMDiff
      (contDiff_sphereS2HemisphereMinus.prodMk contDiff_const).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere
          ⟨sphereS2HemisphereMinus u, sphereS2HemisphereMinus_mem_sphere u⟩ v.1
  have hsub : Set.range (g.parallelPushoff v) ⊆
      Fp '' Metric.closedBall (0 : Euc 2) 1 ∪ Fm '' Metric.closedBall (0 : Euc 2) 1 := by
    rintro _ ⟨x, rfl⟩
    rcases sphereS2_subset_hemisphere_cover x with ⟨u, hu, hux⟩ | ⟨u, hu, hux⟩
    · left
      refine ⟨u, hu, ?_⟩
      change g.extMap (sphereS2HemispherePlus u, v.1) = g.framing (x, v)
      rw [hux, g.extMap_eq x v]
    · right
      refine ⟨u, hu, ?_⟩
      change g.extMap (sphereS2HemisphereMinus u, v.1) = g.framing (x, v)
      rw [hux, g.extMap_eq x v]
  exact isSmooth2DTrace_mono hsub
    ((isSmooth2DTrace_of_contMDiff_euc2 hFp _).union (isSmooth2DTrace_of_contMDiff_euc2 hFm _))

theorem AnnularCInfFramedSphere.isSmooth2DTrace_core {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) :
    IsSmooth2DTrace (Set.range g.core) :=
  g.isSmooth2DTrace_parallelPushoff ⟨0, mem_closedBall_self zero_le_one⟩

lemma sphereLocalParam4D_mem_sphere (θ : SphereS2) (u : Euc 2) :
    sphereLocalParam4D θ u ∈ SphereS2 := by
  unfold sphereLocalParam4D
  split_ifs
  · exact sphereS2HemispherePlus_mem_sphere u
  · exact sphereS2HemisphereMinus_mem_sphere _

lemma sphereLocalParam4D_ne_zero (θ : SphereS2) (u : Euc 2) :
    sphereLocalParam4D θ u ≠ 0 := by
  intro h0
  have h1 : ‖sphereLocalParam4D θ u‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere θ u)
  rw [h0, norm_zero] at h1
  norm_num at h1

private lemma contDiff_sphereLocalParam4D_ann (θ : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D θ) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · unfold sphereS2HemisphereMinusOriented
    refine contDiff_sphereS2HemisphereMinus.comp ?_
    have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 2 => ![u 0, -u 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma sphereLocalParam4D_apply_coord (θ : SphereS2) :
    sphereLocalParam4D θ (sphereLocalCoord4D θ) = θ.1 := by
  have hsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 + θ.1 2 ^ 2 = 1 := by
    have h1 : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have h2 : ‖θ.1‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with h
  · have hden : (1 : ℝ) + θ.1 2 ≠ 0 := by linarith
    have hden2 : 1 + (θ.1 0 / (1 + θ.1 2)) ^ 2 + (θ.1 1 / (1 + θ.1 2)) ^ 2 =
        2 / (1 + θ.1 2) := by
      field_simp [hden]
      nlinarith [hsq]
    ext i
    fin_cases i
    · change 2 * (θ.1 0 / (1 + θ.1 2)) /
        (1 + (θ.1 0 / (1 + θ.1 2)) ^ 2 + (θ.1 1 / (1 + θ.1 2)) ^ 2) = θ.1 0
      rw [hden2]; field_simp [hden]
    · change 2 * (θ.1 1 / (1 + θ.1 2)) /
        (1 + (θ.1 0 / (1 + θ.1 2)) ^ 2 + (θ.1 1 / (1 + θ.1 2)) ^ 2) = θ.1 1
      rw [hden2]; field_simp [hden]
    · change (1 - (θ.1 0 / (1 + θ.1 2)) ^ 2 - (θ.1 1 / (1 + θ.1 2)) ^ 2) /
        (1 + (θ.1 0 / (1 + θ.1 2)) ^ 2 + (θ.1 1 / (1 + θ.1 2)) ^ 2) = θ.1 2
      rw [hden2]; field_simp [hden]; nlinarith [hsq]
  · push Not at h
    have hden : (1 : ℝ) - θ.1 2 ≠ 0 := by linarith
    have hden2' : 1 + (θ.1 0 / (1 - θ.1 2)) ^ 2 + (θ.1 1 / (1 - θ.1 2)) ^ 2 =
        2 / (1 - θ.1 2) := by
      field_simp [hden]
      nlinarith [hsq]
    ext i
    fin_cases i
    · change 2 * (θ.1 0 / (1 - θ.1 2)) /
        (1 + (θ.1 0 / (1 - θ.1 2)) ^ 2 + (-(-(θ.1 1 / (1 - θ.1 2)))) ^ 2) = θ.1 0
      rw [neg_neg, hden2']; field_simp [hden]
    · change 2 * -(-(θ.1 1 / (1 - θ.1 2))) /
        (1 + (θ.1 0 / (1 - θ.1 2)) ^ 2 + (-(-(θ.1 1 / (1 - θ.1 2)))) ^ 2) = θ.1 1
      rw [neg_neg, hden2']; field_simp [hden]
    · change ((θ.1 0 / (1 - θ.1 2)) ^ 2 + (-(-(θ.1 1 / (1 - θ.1 2)))) ^ 2 - 1) /
        (1 + (θ.1 0 / (1 - θ.1 2)) ^ 2 + (-(-(θ.1 1 / (1 - θ.1 2)))) ^ 2) = θ.1 2
      rw [neg_neg, hden2']; field_simp [hden]; nlinarith [hsq]

/-- Local stereographic core map `Euc 2 → M` for an `AnnularCInfFramedSphere` around `θ : SphereS2`. -/
def annularLocalCoreMap4D {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (u : Euc 2) : M :=
  g.extMap (sphereLocalParam4D θ u, (0 : Euc 2))

/-- Alias matching Step 3 naming (`annularSphereLocalCoreMap4D`). -/
abbrev annularSphereLocalCoreMap4D {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (u : Euc 2) : M :=
  annularLocalCoreMap4D g θ u

/-- Local stereographic framed 4D map `Euc4 → M` for an `AnnularCInfFramedSphere` around `θ : SphereS2`. -/
def annularLocalFramedMap4D {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (z : Euc4) : M :=
  g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

/-- Alias matching Step 3 naming (`annularSphereLocalFramedMap4D`). -/
abbrev annularSphereLocalFramedMap4D {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (z : Euc4) : M :=
  annularLocalFramedMap4D g θ z

lemma annularLocalCoreMap4D_apply_coord {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (θ : SphereS2) :
    annularLocalCoreMap4D g θ (sphereLocalCoord4D θ) = g.core θ := by
  unfold annularLocalCoreMap4D
  rw [sphereLocalParam4D_apply_coord θ]
  exact g.extMap_eq θ ⟨0, mem_closedBall_self zero_le_one⟩

private def euc4ProdCLEAnnShared : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun a b =>
       Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
     map_smul' := fun c a =>
       Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
    Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv

lemma contMDiff_annularLocalCoreMap4D {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (θ : SphereS2) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (annularLocalCoreMap4D g θ) :=
  g.contMDiffOn_extMap.comp_contMDiff
    ((contDiff_sphereLocalParam4D_ann θ).prodMk contDiff_const).contMDiff
    (fun u => ⟨sphereLocalParam4D_ne_zero θ u, trivial⟩)

lemma contMDiff_annularSphereLocalCoreMap4D {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (θ : SphereS2) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (annularSphereLocalCoreMap4D g θ) :=
  contMDiff_annularLocalCoreMap4D g θ

lemma contMDiff_annularLocalFramedMap4D {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (θ : SphereS2) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (annularLocalFramedMap4D g θ) := by
  have h1 : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 3 × Euc 2)) ∞
      (fun z : Euc4 => (sphereLocalParam4D θ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) :=
    (((contDiff_sphereLocalParam4D_ann θ).comp euc4ProdCLEAnnShared.contDiff.fst).prodMk
      euc4ProdCLEAnnShared.contDiff.snd).contMDiff
  exact g.contMDiffOn_extMap.comp_contMDiff h1 fun z =>
    ⟨sphereLocalParam4D_ne_zero θ _, trivial⟩

lemma contMDiff_annularSphereLocalFramedMap4D {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (θ : SphereS2) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (annularSphereLocalFramedMap4D g θ) :=
  contMDiff_annularLocalFramedMap4D g θ

lemma contDiffAt_chart_annularLocalFramedMap4D {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (θ : SphereS2) :
    ContDiffAt ℝ ∞ (chartAt Euc4 (g.core θ) ∘ annularLocalFramedMap4D g θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))) := by
  have hpt : annularLocalFramedMap4D g θ (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))) =
      g.core θ := by
    simp only [annularLocalFramedMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact annularLocalCoreMap4D_apply_coord g θ
  have hmd := (contMDiff_annularLocalFramedMap4D g θ).contMDiffAt
    (x := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)))
  rw [contMDiffAt_iff] at hmd
  have hcd := hmd.2
  rw [hpt, modelWithCornersSelf_coe, Set.range_id] at hcd
  simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_def] using
    hcd.contDiffAt Filter.univ_mem

/-! ## Part 2 — Diffeomorphism Pushforward & Smooth Radial Pullback -/

/-- Pushforward of an `AnnularCInfFramedSphere` along any smooth diffeomorphism `e : M₁ ≃ₜ M₂`. -/
def AnnularCInfFramedSphere.compDiffeo
    {M₁ M₂ : Type} [MetricSpace M₁] [ChartedSpace Euc4 M₁] [IsManifold (𝓘(ℝ, Euc4)) ∞ M₁]
    [MetricSpace M₂] [ChartedSpace Euc4 M₂] [IsManifold (𝓘(ℝ, Euc4)) ∞ M₂]
    (g : AnnularCInfFramedSphere M₁ ∅)
    (e : M₁ ≃ₜ M₂) (he_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e) :
    AnnularCInfFramedSphere M₂ ∅ where
  framing := ⟨e ∘ g.framing, e.continuous.comp g.framing.continuous⟩
  disjoint_K := Set.disjoint_empty _
  locally_injective := fun p => by
    obtain ⟨U, hU, hU_inj⟩ := g.locally_injective p
    exact ⟨U, hU, fun a ha b hb hEq => hU_inj ha hb (e.injective hEq)⟩
  extMap := e ∘ g.extMap
  contMDiffOn_extMap := he_sm.comp_contMDiffOn g.contMDiffOn_extMap
  extMap_eq := fun x v => congrArg e (g.extMap_eq x v)

/-- Pushforward along a smooth diffeomorphism preserves `bijective_fderiv` at every `θ : SphereS2`. -/
lemma AnnularCInfFramedSphere.compDiffeo_bijective_fderiv
    {M₁ M₂ : Type} [MetricSpace M₁] [ChartedSpace Euc4 M₁] [IsManifold (𝓘(ℝ, Euc4)) ∞ M₁]
    [MetricSpace M₂] [ChartedSpace Euc4 M₂] [IsManifold (𝓘(ℝ, Euc4)) ∞ M₂]
    (g : AnnularCInfFramedSphere M₁ ∅)
    (e : M₁ ≃ₜ M₂)
    (he_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e)
    (hes_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm)
    (θ : SphereS2)
    (hbij : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.core θ) ∘ annularLocalFramedMap4D g θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g.compDiffeo e he_sm).core θ) ∘
          annularLocalFramedMap4D (g.compDiffeo e he_sm) θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)))) := by
  let p₁ : M₁ := g.core θ
  let p₂ : M₂ := e p₁
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
  let c₁ := chartAt Euc4 p₁
  let c₂ := chartAt Euc4 p₂
  have hpt₁ : annularLocalFramedMap4D g θ z₀ = p₁ := by
    simp only [annularLocalFramedMap4D, z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact annularLocalCoreMap4D_apply_coord g θ
  have hc₁_mem : p₁ ∈ c₁.source := mem_chart_source Euc4 p₁
  have hc₂_mem : p₂ ∈ c₂.source := mem_chart_source Euc4 p₂
  let τ : Euc4 → Euc4 := c₂ ∘ e ∘ c₁.symm
  let τ_inv : Euc4 → Euc4 := c₁ ∘ e.symm ∘ c₂.symm
  have hτ_cd : ContDiffAt ℝ ∞ τ (c₁ p₁) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₁.symm (c₁ p₁) :=
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) p₁)).contMDiffAt
        (c₁.open_target.mem_nhds (c₁.map_source hc₁_mem))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ c₁.symm) (c₁ p₁) :=
      (he_sm (c₁.symm (c₁ p₁))).comp (c₁ p₁) h1
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ τ (c₁ p₁) := by
      have hmem : e (c₁.symm (c₁ p₁)) ∈ c₂.source := by
        rw [c₁.left_inv hc₁_mem]; exact hc₂_mem
      exact (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) p₂)).contMDiffAt
        (c₂.open_source.mem_nhds hmem) |>.comp (c₁ p₁) h2
    exact contMDiffAt_iff_contDiffAt.mp h3
  have hτinv_cd : ContDiffAt ℝ ∞ τ_inv (c₂ p₂) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₂.symm (c₂ p₂) :=
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) p₂)).contMDiffAt
        (c₂.open_target.mem_nhds (c₂.map_source hc₂_mem))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e.symm ∘ c₂.symm) (c₂ p₂) :=
      (hes_sm (c₂.symm (c₂ p₂))).comp (c₂ p₂) h1
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ τ_inv (c₂ p₂) := by
      have hmem : e.symm (c₂.symm (c₂ p₂)) ∈ c₁.source := by
        rw [c₂.left_inv hc₂_mem]
        change e.symm (e p₁) ∈ c₁.source
        rw [e.symm_apply_apply]; exact hc₁_mem
      exact (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) p₁)).contMDiffAt
        (c₁.open_source.mem_nhds hmem) |>.comp (c₂ p₂) h2
    exact contMDiffAt_iff_contDiffAt.mp h3
  have hτ_pt : τ (c₁ p₁) = c₂ p₂ := by
    simp only [τ, Function.comp_def, c₁.left_inv hc₁_mem, p₂]
  have hτ_left : (τ_inv ∘ τ) =ᶠ[𝓝 (c₁ p₁)] id := by
    have hopen : IsOpen (c₁.target ∩ (e ∘ c₁.symm) ⁻¹' c₂.source) :=
      (e.continuous.comp_continuousOn c₁.continuousOn_symm).isOpen_inter_preimage
        c₁.open_target c₂.open_source
    have h0 : c₁ p₁ ∈ c₁.target ∩ (e ∘ c₁.symm) ⁻¹' c₂.source :=
      ⟨c₁.map_source hc₁_mem, by
        change e (c₁.symm (c₁ p₁)) ∈ c₂.source; rw [c₁.left_inv hc₁_mem]; exact hc₂_mem⟩
    filter_upwards [hopen.mem_nhds h0] with u hu
    have hu2 : e (c₁.symm u) ∈ c₂.source := hu.2
    change c₁ (e.symm (c₂.symm (c₂ (e (c₁.symm u))))) = u
    rw [c₂.left_inv hu2, e.symm_apply_apply, c₁.right_inv hu.1]
  have hτ_bij : Function.Bijective (fderiv ℝ τ (c₁ p₁)) := by
    have hcomp := fderiv_comp (c₁ p₁)
      (by rw [hτ_pt]; exact hτinv_cd.differentiableAt (by simp))
      (hτ_cd.differentiableAt (by simp))
    have hid : fderiv ℝ (τ_inv ∘ τ) (c₁ p₁) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [hτ_left.fderiv_eq, (hasFDerivAt_id (c₁ p₁)).fderiv]
    have hinj : Function.Injective (fderiv ℝ τ (c₁ p₁)) := by
      intro u₁ u₂ hEq
      have h1 := congrArg (fderiv ℝ τ_inv (τ (c₁ p₁))) hEq
      change ((fderiv ℝ τ_inv (τ (c₁ p₁))).comp (fderiv ℝ τ (c₁ p₁))) u₁ =
        ((fderiv ℝ τ_inv (τ (c₁ p₁))).comp (fderiv ℝ τ (c₁ p₁))) u₂ at h1
      rw [← hcomp, hid] at h1
      exact h1
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hcomp_ev : (c₂ ∘ annularLocalFramedMap4D (g.compDiffeo e he_sm) θ) =ᶠ[𝓝 z₀]
      (τ ∘ (c₁ ∘ annularLocalFramedMap4D g θ)) := by
    have hcont : ContinuousAt (annularLocalFramedMap4D g θ) z₀ :=
      (contMDiff_annularLocalFramedMap4D g θ).continuous.continuousAt
    have hmem : ∀ᶠ z in 𝓝 z₀, annularLocalFramedMap4D g θ z ∈ c₁.source :=
      hcont.eventually (c₁.open_source.mem_nhds (hpt₁.symm ▸ hc₁_mem))
    filter_upwards [hmem] with z hz
    change c₂ (e (annularLocalFramedMap4D g θ z)) =
      c₂ (e (c₁.symm (c₁ (annularLocalFramedMap4D g θ z))))
    rw [c₁.left_inv hz]
  have hfd_eq : fderiv ℝ (c₂ ∘ annularLocalFramedMap4D (g.compDiffeo e he_sm) θ) z₀ =
      (fderiv ℝ τ (c₁ p₁)).comp (fderiv ℝ (c₁ ∘ annularLocalFramedMap4D g θ) z₀) := by
    rw [hcomp_ev.fderiv_eq,
      fderiv_comp z₀
        (by
          change DifferentiableAt ℝ τ (c₁ (annularLocalFramedMap4D g θ z₀))
          rw [hpt₁]; exact hτ_cd.differentiableAt (by simp))
        ((contDiffAt_chart_annularLocalFramedMap4D g θ).differentiableAt (by simp))]
    change (fderiv ℝ τ (c₁ (annularLocalFramedMap4D g θ z₀))).comp _ = _
    rw [hpt₁]
  change Function.Bijective (fderiv ℝ (c₂ ∘ annularLocalFramedMap4D (g.compDiffeo e he_sm) θ) z₀)
  rw [hfd_eq]
  exact hτ_bij.comp hbij

/-- Smooth radial normalization `(x, w) ↦ (‖x‖⁻¹ • x, Real.smoothTransition (2 - ‖w‖²) • w)`
mapping `annularSphereDomain = {x ≠ 0} × ℝ²` smoothly into `SphereS2 × closedBall 0 √2` while
fixing `SphereS2 × ClosedD2` pointwise. -/
def annularRadialPullback (p : Euc 3 × Euc 2) : Euc 3 × Euc 2 :=
  (‖p.1‖⁻¹ • p.1, Real.smoothTransition (2 - ‖p.2‖ ^ 2) • p.2)

lemma annularRadialPullback_eq_self (x : SphereS2) (v : ClosedD2) :
    annularRadialPullback (x.1, v.1) = (x.1, v.1) := by
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hv2 : 1 ≤ 2 - ‖v.1‖ ^ 2 := by nlinarith [norm_nonneg v.1]
  simp [annularRadialPullback, hx, Real.smoothTransition.one_of_one_le hv2]

lemma annularRadialPullback_mem_target {p : Euc 3 × Euc 2} (hp : p ∈ annularSphereDomain) :
    (annularRadialPullback p).1 ∈ SphereS2 ∧ ‖(annularRadialPullback p).2‖ ^ 2 ≤ 2 := by
  have hxne : p.1 ≠ 0 := hp.1
  have hnpos : 0 < ‖p.1‖ := norm_pos_iff.mpr hxne
  constructor
  · rw [SphereS2, mem_sphere_zero_iff_norm, annularRadialPullback, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hnpos, inv_mul_cancel₀ hnpos.ne']
  · change ‖Real.smoothTransition (2 - ‖p.2‖ ^ 2) • p.2‖ ^ 2 ≤ 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    by_cases h2 : 2 ≤ ‖p.2‖ ^ 2
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
    · push Not at h2
      have h0 := Real.smoothTransition.nonneg (2 - ‖p.2‖ ^ 2)
      have h1 := Real.smoothTransition.le_one (2 - ‖p.2‖ ^ 2)
      have hsq : Real.smoothTransition (2 - ‖p.2‖ ^ 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖p.2‖]

lemma contDiffOn_annularRadialPullback :
    ContDiffOn ℝ ∞ annularRadialPullback annularSphereDomain := by
  have h1 : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => ‖p.1‖⁻¹ • p.1) annularSphereDomain := by
    intro p hp
    have hxne : p.1 ≠ 0 := hp.1
    have hnorm : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => ‖q.1‖) p :=
      (contDiffAt_norm ℝ hxne).comp p contDiffAt_fst
    have hinv : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => ‖q.1‖⁻¹) p :=
      (contDiffAt_inv (𝕜 := ℝ) (norm_ne_zero_iff.mpr hxne)).comp p hnorm
    exact (hinv.smul contDiffAt_fst).contDiffWithinAt
  have h2 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => Real.smoothTransition (2 - ‖p.2‖ ^ 2) • p.2) :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_snd.norm_sq ℝ))).smul contDiff_snd
  exact h1.prodMk h2.contDiffOn

/-! ## Part 3 — Non-Vacuity Audit (Standard Embedded `S² × {0}` in `Euc4`) -/

/-- Standard smooth framed 2-sphere in `Euc4` realized as an `AnnularCInfFramedSphere`. -/
theorem nonvacuity_annularCInfFramedSphere_euc4 :
    ∃ g : AnnularCInfFramedSphere Euc4 ∅,
      Function.Injective g.core ∧
      IsSmooth2DTrace (Set.range g.core) := by
  let ext : Euc 3 × Euc 2 → Euc4 := fun p =>
    WithLp.toLp 2 ![
      (2 + p.2 0) * p.1 0,
      (2 + p.2 0) * p.1 1,
      (2 + p.2 0) * p.1 2,
      p.2 1]
  have hext_cd : ContDiff ℝ ∞ ext := by
    have h0 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (2 + p.2 0) * p.1 0) :=
      (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_fst)
    have h1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (2 + p.2 0) * p.1 1) :=
      (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (2 + p.2 0) * p.1 2) :=
      (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst)
    have h3 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    have hpi : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => fun i : Fin 4 =>
        ![(2 + p.2 0) * p.1 0, (2 + p.2 0) * p.1 1, (2 + p.2 0) * p.1 2, p.2 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i <;> assumption
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
  have hext_inj : ∀ p q : SphereS2 × ClosedD2, ext (p.1.1, p.2.1) = ext (q.1.1, q.2.1) → p = q := by
    rintro ⟨⟨x, hx⟩, ⟨v, hv⟩⟩ ⟨⟨y, hy⟩, ⟨w, hw⟩⟩ hEq
    have h0 : (2 + v 0) * x 0 = (2 + w 0) * y 0 := congrArg (fun z : Euc4 => z 0) hEq
    have h1 : (2 + v 0) * x 1 = (2 + w 0) * y 1 := congrArg (fun z : Euc4 => z 1) hEq
    have h2 : (2 + v 0) * x 2 = (2 + w 0) * y 2 := congrArg (fun z : Euc4 => z 2) hEq
    have h3 : v 1 = w 1 := congrArg (fun z : Euc4 => z 3) hEq
    have hxsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hx)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hysq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hy)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hv0_pos : 0 < 2 + v 0 := by
      have hle : |v 0| ≤ 1 := by
        have := norm_le_pi_norm v 0
        have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
        have := EuclideanSpace.norm_eq v
        have hsq : v 0 ^ 2 ≤ 1 := by
          have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hv2
          simp only [Real.norm_eq_abs, sq_abs] at hv2
          nlinarith [sq_nonneg (v 1)]
        rw [abs_le]; constructor <;> nlinarith
      linarith [(abs_le.mp hle).1]
    have hw0_pos : 0 < 2 + w 0 := by
      have hle : |w 0| ≤ 1 := by
        have hsq : w 0 ^ 2 ≤ 1 := by
          have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
          have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hw2
          simp only [Real.norm_eq_abs, sq_abs] at hw2
          nlinarith [sq_nonneg (w 1)]
        rw [abs_le]; constructor <;> nlinarith
      linarith [(abs_le.mp hle).1]
    have hrad_sq : (2 + v 0) ^ 2 = (2 + w 0) ^ 2 := by
      calc (2 + v 0) ^ 2
          = ((2 + v 0) * x 0) ^ 2 + ((2 + v 0) * x 1) ^ 2 + ((2 + v 0) * x 2) ^ 2 := by
            nlinarith [hxsq]
        _ = ((2 + w 0) * y 0) ^ 2 + ((2 + w 0) * y 1) ^ 2 + ((2 + w 0) * y 2) ^ 2 := by
            rw [h0, h1, h2]
        _ = (2 + w 0) ^ 2 := by nlinarith [hysq]
    have hv0w0 : v 0 = w 0 := by nlinarith
    have hxy : x = y := by
      ext i
      fin_cases i
      · exact mul_left_cancel₀ hv0_pos.ne' (hv0w0 ▸ h0)
      · exact mul_left_cancel₀ hv0_pos.ne' (hv0w0 ▸ h1)
      · exact mul_left_cancel₀ hv0_pos.ne' (hv0w0 ▸ h2)
    have hvw : v = w := by
      ext i; fin_cases i <;> assumption
    exact Prod.ext (Subtype.ext hxy) (Subtype.ext hvw)
  let g : AnnularCInfFramedSphere Euc4 ∅ :=
    { framing := ⟨fun p => ext (p.1.1, p.2.1),
        hext_cd.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)⟩
      disjoint_K := Set.disjoint_empty _
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => hext_inj a b h⟩
      extMap := ext
      contMDiffOn_extMap := hext_cd.contMDiff.contMDiffOn
      extMap_eq := fun _ _ => rfl }
  refine ⟨g, fun x y h => ?_, g.isSmooth2DTrace_core⟩
  exact congrArg Prod.fst (hext_inj (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    (y, ⟨0, mem_closedBall_self zero_le_one⟩) h)

end Poincare4DModern.Outer
