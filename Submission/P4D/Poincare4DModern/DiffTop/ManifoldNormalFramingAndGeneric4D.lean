import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Submission.P4D.Poincare4DModern.DiffTop.CompactSubmanifoldTube
import Submission.P4D.Poincare4DModern.DiffTop.NormalFraming4D
import Submission.P4D.Poincare4DModern.DiffTop.Smooth4DApproximation
import Submission.P4D.Poincare4DModern.DiffTop.GenericSurfaceImmersion4D
import Submission.P4D.Poincare4DModern.DiffTop.KupkaSmaleTransversality5D
import Submission.P4D.Poincare4DModern.Core.TransverseChartAndFramedDisc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global `C^∞` Normal Framing, `CInfFramedDisc` Builder & Whitney Generic Immersions on Smooth 4-Manifolds
(Hirsch *Differential Topology* Ch. 2–4; Freedman–Quinn §1.2; Behrens–Kalmár–Kim–Powell–Ray 2021 Ch. 11, 15, 16)

This module lifts the Euclidean normal-framing and Whitney generic surface immersion engines to
**ARBITRARY smooth metrizable 4-manifolds `M`**, supplying the complete differential-topological
bridge between continuous controlled discs, generic self-transverse immersions, `CInfFramedDisc`s,
and literal `SmoothTransverseChart`s for both Pillar 1 (BKKPR Disc Embedding) and Pillar 2
(5D middle-level Whitney cancellation):

1. **Part 1 — Chart-Invariant Immersions & Global `C^∞` Manifold Normal 2-Frame
   (`exists_manifold_normal_frame_2_4` & `rotateManifoldNormalFrame`)**:
   - Defines `IsManifoldImmersionAt (m₁ m : ℕ) f x` and proves chart-invariance across the full
     maximal atlas `IsManifold.maximalAtlas`.
   - Inside a `CompactSubmanifoldTube 4 M (f '' closedBall 0 1)`, constructs the intrinsic smooth
     manifold normal projection `manNormalProj T f x v := T.P_tan (f x) v - ⟪t₀, v⟫ • t₀ - ⟪t₁, v⟫ • t₁`,
     finds an initial orthonormal 2-frame in `Im(T.P_tan (f 0)) ∩ (span{t₀, t₁})ᗮ` (`finrank ≥ 2`),
     and iterates discrete radial Kato parallel transport to produce a **GLOBAL `C^∞` ORTHONORMAL
     NORMAL 2-FRAME `(ν₀, ν₁ : Euc 2 → Euc T.N)`** tangent to `Φ(M)` and orthogonal to `D(Φ ∘ f)`,
     together with arbitrary smooth angular framing rotation `rotateManifoldNormalFrame`.

2. **Part 2 — Global `C^∞` Manifold Tubular Framing & `CInfFramedDisc` Builder
   (`exists_manifold_tubular_framing_of_immersion_2_4` & `exists_cinfFramedDisc_of_immersion_2_4`)**:
   - Uses `radialBallSquash` + `T.π (T.Φ (f (qL z)) + δ • (qR z 0 • ν₀ (qL z) + qR z 1 • ν₁ (qL z)))`
     to build a **GLOBALLY `C^∞`** tubular framing `E : Euc4 → M` on ALL of `Euc4` with exact
     bijective chart differentials on all of `StandardHandle`, avoiding closed `K`, preserving
     `HasControlDiameter r δ`, and globally injective on `attachingRegion` whenever `f` is injective
     on `SphereS1`.
   - Feeds directly into `TransverseChartAndFramedDisc4D.cinfFramedDisc_of_bijective_normalExp_manifold`
     to produce a **GENUINE `(b : FramedDiskBoundary M K, D : CInfFramedDisc b)`**!

3. **Part 3 — Unconditional Whitney 4D Generic Self-Transverse Surface Immersion on ANY Smooth
   4-Manifold `M` (`exists_manifold_generic_immersion_2_4`)**:
   - Perturbs ANY `C^∞` map `f : U ⊆ Euc 2 → M` on compact `K₀ ⊆ U` by `< ε` (preserving disjointness
     from closed `K` and `HasControlDiameter r δ`) into a `C^∞` **self-transverse smooth immersion**
     `g : U → M` with `IsManifoldImmersionAt 2 4 g x` on an open `U₁ ⊇ K₀`, `IsManifoldTransverseAt 4 g g x y`
     for all `x ≠ y ∈ K₀`, and **FINITELY MANY** double points on `K₀`!

4. **Part 4 — Literal `SmoothTransverseChart` Wrapper, End-to-End Controlled Generic Disc Builder &
   Non-Vacuity Witness**:
   - `exists_smoothTransverseChart_of_manifold_transverse`: produces a literal `SmoothTransverseChart`
     directly from `IsManifoldTransverseAt 4 g₁ g₂ x₁ x₂`.
   - `exists_controlled_generic_immersion_of_continuous_disc_4d`: chains `Smooth4DApproximation` +
     Part 3 + `exists_smoothTransverseChart_of_manifold_transverse` on ANY continuous `< δ`-controlled
     disc in `M \ K`.
   - Concrete non-vacuity witness on a curved paraboloid immersion in `ℝ⁴`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Function Filter
open Poincare4DModern.Core
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Part 1 — Chart-Invariant Immersions & Global `C^∞` Normal 2-Frame on Smooth 4-Manifolds -/

section ManifoldNormalFrame

/-- **Chart-Invariant Smooth Immersion Predicate on ANY Smooth `m`-Manifold `M`**:
`f : Euc m₁ → M` is a smooth immersion at `x` if its differential in the canonical chart
`chartAt (Euc m) (f x)` is injective. -/
def IsManifoldImmersionAt (m₁ m : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (f : Euc m₁ → M) (x : Euc m₁) : Prop :=
  Function.Injective (fderiv ℝ ((chartAt (Euc m) (f x)) ∘ f) x)

/-- **Chart-Invariance of `IsManifoldImmersionAt`**:
For ANY maximal-atlas chart `e` containing `f x`, `IsManifoldImmersionAt m₁ m f x` holds iff
`Function.Injective (fderiv ℝ (e ∘ f) x)`! -/
theorem isManifoldImmersionAt_iff_chart {m₁ m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {f : Euc m₁ → M} {x : Euc m₁}
    (hf : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ f x)
    {e : OpenPartialHomeomorph M (Euc m)}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (hx_src : f x ∈ e.source) :
    IsManifoldImmersionAt m₁ m f x ↔ Function.Injective (fderiv ℝ (e ∘ f) x) := by
  let e₀ := chartAt (Euc m) (f x)
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (f x)
  have htransfer : ∀ (e₁ e₂ : OpenPartialHomeomorph M (Euc m)),
      e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M →
      e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M →
      f x ∈ e₁.source → f x ∈ e₂.source →
      Function.Injective (fderiv ℝ (e₁ ∘ f) x) →
      Function.Injective (fderiv ℝ (e₂ ∘ f) x) := by
    intro e₁ e₂ he₁ he₂ h1 h2 hinj1
    have htr_cd : ContDiffAt ℝ ∞ (e₂ ∘ e₁.symm) (e₁ (f x)) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ (e₂ ∘ e₁.symm) (e₁ (f x)) :=
        ((contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt
          (e₂.open_source.mem_nhds (by rwa [e₁.left_inv h1]))).comp (e₁ (f x))
          ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
            (e₁.open_target.mem_nhds (e₁.map_source h1)))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hinv_cd : ContDiffAt ℝ ∞ (e₁ ∘ e₂.symm) (e₂ (f x)) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ (e₁ ∘ e₂.symm) (e₂ (f x)) :=
        ((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
          (e₁.open_source.mem_nhds (by rwa [e₂.left_inv h2]))).comp (e₂ (f x))
          ((contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt
            (e₂.open_target.mem_nhds (e₂.map_source h2)))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    let L : Euc m →L[ℝ] Euc m := fderiv ℝ (e₂ ∘ e₁.symm) (e₁ (f x))
    let Linv : Euc m →L[ℝ] Euc m := fderiv ℝ (e₁ ∘ e₂.symm) (e₂ (f x))
    have hLinvL : Linv.comp L = ContinuousLinearMap.id ℝ (Euc m) := by
      have hev : (e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) =ᶠ[𝓝 (e₁ (f x))] id := by
        have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
          e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
        have hmem : e₁ (f x) ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
          ⟨e₁.map_source h1, by rwa [Set.mem_preimage, e₁.left_inv h1]⟩
        filter_upwards [hopen.mem_nhds hmem] with u hu
        simp only [Function.comp_apply, id_eq]
        rw [e₂.left_inv hu.2, e₁.right_inv hu.1]
      have h1' : HasFDerivAt (e₁ ∘ e₂.symm) Linv ((e₂ ∘ e₁.symm) (e₁ (f x))) := by
        simpa [Function.comp_apply, e₁.left_inv h1] using (hinv_cd.differentiableAt (by simp)).hasFDerivAt
      have h2' : HasFDerivAt (e₂ ∘ e₁.symm) L (e₁ (f x)) :=
        (htr_cd.differentiableAt (by simp)).hasFDerivAt
      exact ((h1'.comp (e₁ (f x)) h2').congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (e₁ (f x)))
    have hL_inj : Function.Injective L := fun u v huv => by
      have h := congrArg Linv huv
      have hu := DFunLike.congr_fun hLinvL u
      have hv := DFunLike.congr_fun hLinvL v
      simpa using hu.symm.trans (h.trans hv)
    have hf_d1 : DifferentiableAt ℝ (e₁ ∘ f) x := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ (e₁ ∘ f) x :=
        ((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds h1)).comp x hf
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hfd_eq : fderiv ℝ (e₂ ∘ f) x = L.comp (fderiv ℝ (e₁ ∘ f) x) := by
      have hev : (e₂ ∘ f) =ᶠ[𝓝 x] (e₂ ∘ e₁.symm) ∘ (e₁ ∘ f) := by
        filter_upwards [hf.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds h1)] with z hz
        simp only [Function.comp_apply]
        rw [e₁.left_inv hz]
      exact (((htr_cd.differentiableAt (by simp)).hasFDerivAt.comp x hf_d1.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
    rw [hfd_eq]
    exact hL_inj.comp hinj1
  exact ⟨htransfer e₀ e he₀ he (mem_chart_source (Euc m) (f x)) hx_src,
         htransfer e e₀ he he₀ hx_src (mem_chart_source (Euc m) (f x))⟩

private def mn_e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private def mn_e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma mn_euc2_decomp (h : Euc 2) : h = (h 0) • mn_e0 + (h 1) • mn_e1 := by
  ext i; fin_cases i <;> simp [mn_e0, mn_e1, EuclideanSpace.single]

private def mn_d0 {N : ℕ} (g : Euc 2 → Euc N) (x : Euc 2) : Euc N := fderiv ℝ g x mn_e0
private def mn_d1 {N : ℕ} (g : Euc 2 → Euc N) (x : Euc 2) : Euc N := fderiv ℝ g x mn_e1

private lemma mn_contDiffOn_normalize {k N : ℕ} {U : Set (Euc k)} {v : Euc k → Euc N}
    (hv : ContDiffOn ℝ ∞ v U) (hne : ∀ x ∈ U, v x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => ‖v x‖⁻¹ • v x) U := by
  have hnorm : ContDiffOn ℝ ∞ (fun x => ‖v x‖) U := fun x hx =>
    (contDiffAt_norm ℝ (hne x hx)).comp_contDiffWithinAt x (hv x hx)
  exact (hnorm.inv (fun x hx => norm_ne_zero_iff.mpr (hne x hx))).smul hv

/-- First smooth unit tangent vector in `Euc N` along `g : Euc 2 → Euc N`. -/
def manTan0 {N : ℕ} (g : Euc 2 → Euc N) (x : Euc 2) : Euc N :=
  ‖mn_d0 g x‖⁻¹ • mn_d0 g x

/-- Gram–Schmidt orthogonalized second tangent vector in `Euc N`. -/
def manTanW1 {N : ℕ} (g : Euc 2 → Euc N) (x : Euc 2) : Euc N :=
  mn_d1 g x - ⟪manTan0 g x, mn_d1 g x⟫ • manTan0 g x

/-- Second smooth unit tangent vector in `Euc N` along `g : Euc 2 → Euc N`. -/
def manTan1 {N : ℕ} (g : Euc 2 → Euc N) (x : Euc 2) : Euc N :=
  ‖manTanW1 g x‖⁻¹ • manTanW1 g x

/-- Smooth manifold normal orthogonal projection onto `T_{f x} Φ(M) ∩ (T_x (Φ ∘ f))ᗮ` in `Euc T.N`. -/
def manNormalProj {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) (f : Euc 2 → M) (x : Euc 2) (v : Euc T.N) : Euc T.N :=
  T.P_tan (f x) v - ⟪manTan0 (T.Φ ∘ f) x, v⟫ • manTan0 (T.Φ ∘ f) x -
    ⟪manTan1 (T.Φ ∘ f) x, v⟫ • manTan1 (T.Φ ∘ f) x

private lemma mn_d0_ne_zero {N : ℕ} {g : Euc 2 → Euc N} {x : Euc 2}
    (himm : Function.Injective (fderiv ℝ g x)) : mn_d0 g x ≠ 0 := by
  intro h0
  have he : mn_e0 = 0 := (injective_iff_map_eq_zero _).mp himm mn_e0 h0
  have h1 : mn_e0 0 = 0 := congrArg (fun u : Euc 2 => u 0) he
  simp [mn_e0, EuclideanSpace.single] at h1

private lemma manTanW1_ne_zero {N : ℕ} {g : Euc 2 → Euc N} {x : Euc 2}
    (himm : Function.Injective (fderiv ℝ g x)) : manTanW1 g x ≠ 0 := by
  intro h0
  have hcomb : fderiv ℝ g x (mn_e1 - (⟪manTan0 g x, mn_d1 g x⟫ * ‖mn_d0 g x‖⁻¹) • mn_e0) = 0 := by
    rw [map_sub, map_smul]
    change mn_d1 g x - (⟪manTan0 g x, mn_d1 g x⟫ * ‖mn_d0 g x‖⁻¹) • mn_d0 g x = 0
    rw [mul_smul]
    exact h0
  have he : mn_e1 - (⟪manTan0 g x, mn_d1 g x⟫ * ‖mn_d0 g x‖⁻¹) • mn_e0 = 0 :=
    (injective_iff_map_eq_zero _).mp himm _ hcomb
  have h1 := congrArg (fun u : Euc 2 => u 1) he
  simp [mn_e0, mn_e1, EuclideanSpace.single] at h1

private lemma manTan_orthonormal {N : ℕ} {g : Euc 2 → Euc N} {x : Euc 2}
    (himm : Function.Injective (fderiv ℝ g x)) :
    ‖manTan0 g x‖ = 1 ∧ ‖manTan1 g x‖ = 1 ∧ ⟪manTan0 g x, manTan1 g x⟫ = 0 := by
  have hd0 := mn_d0_ne_zero himm
  have hw1 := manTanW1_ne_zero himm
  have hn0 : ‖manTan0 g x‖ = 1 := by
    unfold manTan0
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hd0),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd0)]
  have hn1 : ‖manTan1 g x‖ = 1 := by
    unfold manTan1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw1),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw1)]
  have hperp : ⟪manTan0 g x, manTan1 g x⟫ = 0 := by
    unfold manTan1 manTanW1
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn0,
      one_pow, mul_one, sub_self, mul_zero]
  exact ⟨hn0, hn1, hperp⟩

private lemma manTan_contDiffOn {N : ℕ} {g : Euc 2 → Euc N} {U : Set (Euc 2)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ g x)) :
    ContDiffOn ℝ ∞ (manTan0 g) U ∧ ContDiffOn ℝ ∞ (manTan1 g) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
  have hd0 : ContDiffOn ℝ ∞ (mn_d0 g) U :=
    (ContinuousLinearMap.apply ℝ (Euc N) mn_e0).contDiff.comp_contDiffOn hfd
  have hd1 : ContDiffOn ℝ ∞ (mn_d1 g) U :=
    (ContinuousLinearMap.apply ℝ (Euc N) mn_e1).contDiff.comp_contDiffOn hfd
  have ht0 : ContDiffOn ℝ ∞ (manTan0 g) U :=
    mn_contDiffOn_normalize hd0 (fun x hx => mn_d0_ne_zero (himm x hx))
  have hw1 : ContDiffOn ℝ ∞ (manTanW1 g) U := hd1.sub ((ht0.inner ℝ hd1).smul ht0)
  have ht1 : ContDiffOn ℝ ∞ (manTan1 g) U :=
    mn_contDiffOn_normalize hw1 (fun x hx => manTanW1_ne_zero (himm x hx))
  exact ⟨ht0, ht1⟩

/-- Helper: `T.P_tan p` is symmetric, idempotent, and non-expansive on `T.U₀`. -/
private lemma P_tan_props {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) {p : M} (hp : p ∈ T.U₀) :
    (∀ v : Euc T.N, T.P_tan p (T.P_tan p v) = T.P_tan p v) ∧
    (∀ v w : Euc T.N, ⟪T.P_tan p v, w⟫ = ⟪v, T.P_tan p w⟫) ∧
    (∀ v : Euc T.N, ‖T.P_tan p v‖ ≤ ‖v‖) := by
  let e := chartAt Euc4 p
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
  have hsrc : p ∈ e.source := mem_chart_source Euc4 p
  have hinj := T.immersion_Φ p hp e he hsrc
  rw [T.P_tan_eq_chart p hp e he hsrc]
  exact ⟨orthoProjOfInj_idempotent hinj, orthoProjOfInj_symmetric hinj, norm_orthoProjOfInj_le hinj⟩

/-- Helper: for a smooth immersion `f : U → M` into `T.U₀`, `g := T.Φ ∘ f` is a smooth Euclidean
immersion whose derivative lies inside `Im(T.P_tan (f x))`. -/
private lemma comp_tube_immersion_props {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) {f : Euc 2 → M} {x : Euc 2}
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f x)
    (hfx : f x ∈ T.U₀) (himm : IsManifoldImmersionAt 2 4 f x) :
    Function.Injective (fderiv ℝ (T.Φ ∘ f) x) ∧
    (∀ h : Euc 2, T.P_tan (f x) (fderiv ℝ (T.Φ ∘ f) x h) = fderiv ℝ (T.Φ ∘ f) x h) ∧
    T.P_tan (f x) (manTan0 (T.Φ ∘ f) x) = manTan0 (T.Φ ∘ f) x ∧
    T.P_tan (f x) (manTan1 (T.Φ ∘ f) x) = manTan1 (T.Φ ∘ f) x := by
  let e := chartAt Euc4 (f x)
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f x)
  have hsrc : f x ∈ e.source := mem_chart_source Euc4 (f x)
  have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e (f x)) := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc T.N)) ∞ (T.Φ ∘ e.symm) (e (f x)) :=
      (T.contMDiff_Φ (e.symm (e (f x)))).comp (e (f x))
        ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hsrc)))
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hef_cd : ContDiffAt ℝ ∞ (e ∘ f) x := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ f) x :=
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp x hf
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hev : (T.Φ ∘ f) =ᶠ[𝓝 x] (T.Φ ∘ e.symm) ∘ (e ∘ f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with z hz
    simp only [Function.comp_apply]
    rw [e.left_inv hz]
  have hfd_comp : fderiv ℝ (T.Φ ∘ f) x =
      (fderiv ℝ (T.Φ ∘ e.symm) (e (f x))).comp (fderiv ℝ (e ∘ f) x) :=
    (((hΦe_cd.differentiableAt (by simp)).hasFDerivAt.comp x
      (hef_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev).fderiv
  have hΦ_inj : Function.Injective (fderiv ℝ (T.Φ ∘ e.symm) (e (f x))) :=
    T.immersion_Φ (f x) hfx e he hsrc
  have hg_inj : Function.Injective (fderiv ℝ (T.Φ ∘ f) x) := by
    rw [hfd_comp]; exact hΦ_inj.comp himm
  have hP_df : ∀ h : Euc 2, T.P_tan (f x) (fderiv ℝ (T.Φ ∘ f) x h) = fderiv ℝ (T.Φ ∘ f) x h := by
    intro h
    rw [T.P_tan_eq_chart (f x) hfx e he hsrc, hfd_comp, ContinuousLinearMap.comp_apply]
    exact orthoProjOfInj_apply_mem hΦ_inj _
  have hP_t0 : T.P_tan (f x) (manTan0 (T.Φ ∘ f) x) = manTan0 (T.Φ ∘ f) x := by
    unfold manTan0 mn_d0; rw [map_smul, hP_df mn_e0]
  have hP_t1 : T.P_tan (f x) (manTan1 (T.Φ ∘ f) x) = manTan1 (T.Φ ∘ f) x := by
    unfold manTan1 manTanW1 mn_d1
    rw [map_smul, map_sub, map_smul, hP_df mn_e1, hP_t0]
  exact ⟨hg_inj, hP_df, hP_t0, hP_t1⟩

private lemma manNormalProj_props {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) {f : Euc 2 → M} {x : Euc 2}
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f x)
    (hfx : f x ∈ T.U₀) (himm : IsManifoldImmersionAt 2 4 f x) (v : Euc T.N) :
    T.P_tan (f x) (manNormalProj T f x v) = manNormalProj T f x v ∧
    ⟪manTan0 (T.Φ ∘ f) x, manNormalProj T f x v⟫ = 0 ∧
    ⟪manTan1 (T.Φ ∘ f) x, manNormalProj T f x v⟫ = 0 ∧
    (∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) x h, manNormalProj T f x v⟫ = 0) ∧
    ‖manNormalProj T f x v‖ ≤ ‖v‖ := by
  obtain ⟨hg_inj, _, hPt0, hPt1⟩ := comp_tube_immersion_props T hf hfx himm
  obtain ⟨hPidem, hPsym, hPnorm⟩ := P_tan_props T hfx
  obtain ⟨hn0, hn1, h01⟩ := manTan_orthonormal hg_inj
  have h10 : ⟪manTan1 (T.Φ ∘ f) x, manTan0 (T.Φ ∘ f) x⟫ = 0 := by rw [real_inner_comm, h01]
  have hP_inv : T.P_tan (f x) (manNormalProj T f x v) = manNormalProj T f x v := by
    unfold manNormalProj
    rw [map_sub, map_sub, map_smul, map_smul, hPidem v, hPt0, hPt1]
  have hp0 : ⟪manTan0 (T.Φ ∘ f) x, manNormalProj T f x v⟫ = 0 := by
    unfold manNormalProj
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      ← hPsym, hPt0, real_inner_self_eq_norm_sq, hn0, h01]
    ring
  have hp1 : ⟪manTan1 (T.Φ ∘ f) x, manNormalProj T f x v⟫ = 0 := by
    unfold manNormalProj
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      ← hPsym, hPt1, real_inner_self_eq_norm_sq, hn1, h10]
    ring
  have hpdf : ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) x h, manNormalProj T f x v⟫ = 0 := by
    intro h
    have hd0_eq : mn_d0 (T.Φ ∘ f) x = ‖mn_d0 (T.Φ ∘ f) x‖ • manTan0 (T.Φ ∘ f) x := by
      unfold manTan0
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (mn_d0_ne_zero hg_inj)), one_smul]
    have hd1_eq : mn_d1 (T.Φ ∘ f) x = ‖manTanW1 (T.Φ ∘ f) x‖ • manTan1 (T.Φ ∘ f) x +
        ⟪manTan0 (T.Φ ∘ f) x, mn_d1 (T.Φ ∘ f) x⟫ • manTan0 (T.Φ ∘ f) x := by
      have h1 : manTanW1 (T.Φ ∘ f) x = ‖manTanW1 (T.Φ ∘ f) x‖ • manTan1 (T.Φ ∘ f) x := by
        unfold manTan1
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (manTanW1_ne_zero hg_inj)), one_smul]
      unfold manTanW1 at h1
      exact eq_add_of_sub_eq h1
    have hdecomp : fderiv ℝ (T.Φ ∘ f) x h =
        (h 0) • mn_d0 (T.Φ ∘ f) x + (h 1) • mn_d1 (T.Φ ∘ f) x := by
      conv_lhs => rw [mn_euc2_decomp h]
      simp [map_add, map_smul, mn_d0, mn_d1]
    rw [hdecomp, hd0_eq, hd1_eq, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_add_left, inner_smul_left, inner_smul_left, hp0, hp1]
    simp
  have hnorm_le : ‖manNormalProj T f x v‖ ≤ ‖v‖ := by
    let p : Euc T.N := manNormalProj T f x v
    let c0 : ℝ := ⟪manTan0 (T.Φ ∘ f) x, v⟫
    let c1 : ℝ := ⟪manTan1 (T.Φ ∘ f) x, v⟫
    have hsplit : T.P_tan (f x) v = p + c0 • manTan0 (T.Φ ∘ f) x + c1 • manTan1 (T.Φ ∘ f) x := by
      dsimp only [p, c0, c1, manNormalProj]; abel
    have hp0p : ⟪manTan0 (T.Φ ∘ f) x, p⟫ = 0 := hp0
    have hp1p : ⟪manTan1 (T.Φ ∘ f) x, p⟫ = 0 := hp1
    have hp0' : ⟪p, manTan0 (T.Φ ∘ f) x⟫ = 0 := by rw [real_inner_comm]; exact hp0
    have hp1' : ⟪p, manTan1 (T.Φ ∘ f) x⟫ = 0 := by rw [real_inner_comm]; exact hp1
    have hsq : ‖T.P_tan (f x) v‖ ^ 2 = ‖p‖ ^ 2 + c0 ^ 2 + c1 ^ 2 := by
      calc ‖T.P_tan (f x) v‖ ^ 2 = ⟪T.P_tan (f x) v, T.P_tan (f x) v⟫ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪p + c0 • manTan0 (T.Φ ∘ f) x + c1 • manTan1 (T.Φ ∘ f) x,
             p + c0 • manTan0 (T.Φ ∘ f) x + c1 • manTan1 (T.Φ ∘ f) x⟫ := by rw [hsplit]
        _ = ‖p‖ ^ 2 + c0 ^ 2 + c1 ^ 2 := by
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn0, hn1, h01, h10,
              hp0p, hp1p, hp0', hp1']
            ring
    have hle1 : ‖p‖ ≤ ‖T.P_tan (f x) v‖ := by
      have hsq_le : ‖p‖ ^ 2 ≤ ‖T.P_tan (f x) v‖ ^ 2 := by
        nlinarith [sq_nonneg c0, sq_nonneg c1]
      nlinarith [norm_nonneg p, norm_nonneg (T.P_tan (f x) v)]
    exact hle1.trans (hPnorm v)
  exact ⟨hP_inv, hp0, hp1, hpdf, hnorm_le⟩

private lemma manNormalProj_self_of_orth {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) {f : Euc 2 → M} {x : Euc 2} {v : Euc T.N}
    (hPv : T.P_tan (f x) v = v)
    (h0 : ⟪manTan0 (T.Φ ∘ f) x, v⟫ = 0) (h1 : ⟪manTan1 (T.Φ ∘ f) x, v⟫ = 0) :
    manNormalProj T f x v = v := by
  unfold manNormalProj
  rw [hPv, h0, h1, zero_smul, zero_smul, sub_zero, sub_zero]

private lemma norm_manNormalProj_sub_le {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) {f : Euc 2 → M} {x y : Euc 2}
    (hfx_inj : Function.Injective (fderiv ℝ (T.Φ ∘ f) x))
    (hfy_inj : Function.Injective (fderiv ℝ (T.Φ ∘ f) y)) (v : Euc T.N) :
    ‖manNormalProj T f x v - manNormalProj T f y v‖ ≤
      (‖T.P_tan (f x) - T.P_tan (f y)‖ +
        2 * ‖manTan0 (T.Φ ∘ f) x - manTan0 (T.Φ ∘ f) y‖ +
        2 * ‖manTan1 (T.Φ ∘ f) x - manTan1 (T.Φ ∘ f) y‖) * ‖v‖ := by
  have hterm : ∀ (a b : Euc T.N), ‖a‖ = 1 → ‖b‖ = 1 →
      ‖⟪a, v⟫ • a - ⟪b, v⟫ • b‖ ≤ 2 * ‖a - b‖ * ‖v‖ := fun a b ha hb => by
    have hsplit : ⟪a, v⟫ • a - ⟪b, v⟫ • b = ⟪a - b, v⟫ • a + ⟪b, v⟫ • (a - b) := by
      rw [inner_sub_left, sub_smul, smul_sub]; abel
    rw [hsplit]
    calc ‖⟪a - b, v⟫ • a + ⟪b, v⟫ • (a - b)‖
        ≤ ‖⟪a - b, v⟫ • a‖ + ‖⟪b, v⟫ • (a - b)‖ := norm_add_le _ _
      _ = |⟪a - b, v⟫| * ‖a‖ + |⟪b, v⟫| * ‖a - b‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (‖a - b‖ * ‖v‖) * 1 + (‖b‖ * ‖v‖) * ‖a - b‖ := by
          rw [ha]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) zero_le_one)
            (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
      _ = 2 * ‖a - b‖ * ‖v‖ := by rw [hb]; ring
  have hsplitP : manNormalProj T f x v - manNormalProj T f y v =
      ((T.P_tan (f x) - T.P_tan (f y)) v -
        (⟪manTan0 (T.Φ ∘ f) x, v⟫ • manTan0 (T.Φ ∘ f) x -
          ⟪manTan0 (T.Φ ∘ f) y, v⟫ • manTan0 (T.Φ ∘ f) y)) -
      (⟪manTan1 (T.Φ ∘ f) x, v⟫ • manTan1 (T.Φ ∘ f) x -
        ⟪manTan1 (T.Φ ∘ f) y, v⟫ • manTan1 (T.Φ ∘ f) y) := by
    unfold manNormalProj
    simp only [sub_apply]
    abel
  rw [hsplitP]
  have h0 : ‖(T.P_tan (f x) - T.P_tan (f y)) v‖ ≤ ‖T.P_tan (f x) - T.P_tan (f y)‖ * ‖v‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h1 := hterm (manTan0 (T.Φ ∘ f) x) (manTan0 (T.Φ ∘ f) y)
    (manTan_orthonormal hfx_inj).1 (manTan_orthonormal hfy_inj).1
  have h2 := hterm (manTan1 (T.Φ ∘ f) x) (manTan1 (T.Φ ∘ f) y)
    (manTan_orthonormal hfx_inj).2.1 (manTan_orthonormal hfy_inj).2.1
  calc ‖((T.P_tan (f x) - T.P_tan (f y)) v - _) - _‖
      ≤ ‖(T.P_tan (f x) - T.P_tan (f y)) v - _‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ (‖(T.P_tan (f x) - T.P_tan (f y)) v‖ + ‖_‖) + ‖_‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (‖T.P_tan (f x) - T.P_tan (f y)‖ * ‖v‖ +
          2 * ‖manTan0 (T.Φ ∘ f) x - manTan0 (T.Φ ∘ f) y‖ * ‖v‖) +
        2 * ‖manTan1 (T.Φ ∘ f) x - manTan1 (T.Φ ∘ f) y‖ * ‖v‖ :=
        add_le_add (add_le_add h0 h1) h2
    _ = _ := by ring

/-- One discrete Kato parallel-transport step in `Euc T.N` along a smooth manifold immersion. -/
def manKatoStep {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) (f : Euc 2 → M) (y : Euc 2)
    (p : Euc T.N × Euc T.N) : Euc T.N × Euc T.N :=
  let a0 := manNormalProj T f y p.1
  let a1 := manNormalProj T f y p.2
  let u0 := ‖a0‖⁻¹ • a0
  let b1 := a1 - ⟪u0, a1⟫ • u0
  let u1 := ‖b1‖⁻¹ • b1
  (u0, u1)

private lemma manKatoStep_good {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) {f : Euc 2 → M} {y : Euc 2}
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f y)
    (hfy : f y ∈ T.U₀) (himm : IsManifoldImmersionAt 2 4 f y)
    {v₀ v₁ : Euc T.N}
    (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv01 : ⟪v₀, v₁⟫ = 0)
    (hd0 : ‖manNormalProj T f y v₀ - v₀‖ < 1 / 4)
    (hd1 : ‖manNormalProj T f y v₁ - v₁‖ < 1 / 4) :
    let a0 := manNormalProj T f y v₀
    let a1 := manNormalProj T f y v₁
    let u0 := ‖a0‖⁻¹ • a0
    let b1 := a1 - ⟪u0, a1⟫ • u0
    a0 ≠ 0 ∧ b1 ≠ 0 ∧
    ‖(manKatoStep T f y (v₀, v₁)).1‖ = 1 ∧
    ‖(manKatoStep T f y (v₀, v₁)).2‖ = 1 ∧
    ⟪(manKatoStep T f y (v₀, v₁)).1, (manKatoStep T f y (v₀, v₁)).2⟫ = 0 ∧
    T.P_tan (f y) (manKatoStep T f y (v₀, v₁)).1 = (manKatoStep T f y (v₀, v₁)).1 ∧
    T.P_tan (f y) (manKatoStep T f y (v₀, v₁)).2 = (manKatoStep T f y (v₀, v₁)).2 ∧
    ⟪manTan0 (T.Φ ∘ f) y, (manKatoStep T f y (v₀, v₁)).1⟫ = 0 ∧
    ⟪manTan1 (T.Φ ∘ f) y, (manKatoStep T f y (v₀, v₁)).1⟫ = 0 ∧
    ⟪manTan0 (T.Φ ∘ f) y, (manKatoStep T f y (v₀, v₁)).2⟫ = 0 ∧
    ⟪manTan1 (T.Φ ∘ f) y, (manKatoStep T f y (v₀, v₁)).2⟫ = 0 := by
  intro a0 a1 u0 b1
  rcases manNormalProj_props T hf hfy himm v₀ with ⟨hPa0, hp00, hp01, _, _⟩
  rcases manNormalProj_props T hf hfy himm v₁ with ⟨hPa1, hp10, hp11, _, ha1_n⟩
  have ha0_ge : 3 / 4 < ‖a0‖ := by
    have htri : ‖v₀‖ ≤ ‖a0‖ + ‖a0 - v₀‖ := by
      have := norm_add_le a0 (v₀ - a0); simpa [norm_sub_rev] using this
    linarith
  have ha1_ge : 3 / 4 < ‖a1‖ := by
    have htri : ‖v₁‖ ≤ ‖a1‖ + ‖a1 - v₁‖ := by
      have := norm_add_le a1 (v₁ - a1); simpa [norm_sub_rev] using this
    linarith
  have ha1_le : ‖a1‖ ≤ 1 := ha1_n.trans hv₁.le
  have ha0_ne : a0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hu0_norm : ‖u0‖ = 1 := by
    dsimp only [u0]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr ha0_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0_ne)]
  have hinner_a : |⟪a0, a1⟫| < 1 / 2 := by
    have hsplit : ⟪a0, a1⟫ = ⟪a0 - v₀, a1⟫ + ⟪v₀, a1 - v₁⟫ := by
      rw [inner_sub_left, inner_sub_right, hv01]; ring
    rw [hsplit]
    calc |⟪a0 - v₀, a1⟫ + ⟪v₀, a1 - v₁⟫|
        ≤ |⟪a0 - v₀, a1⟫| + |⟪v₀, a1 - v₁⟫| := abs_add_le _ _
      _ ≤ ‖a0 - v₀‖ * ‖a1‖ + ‖v₀‖ * ‖a1 - v₁‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ < (1 / 4) * 1 + 1 * (1 / 4) := by
          have h1 : ‖a0 - v₀‖ * ‖a1‖ ≤ ‖a0 - v₀‖ * 1 :=
            mul_le_mul_of_nonneg_left ha1_le (norm_nonneg _)
          rw [hv₀]; linarith
      _ = 1 / 2 := by norm_num
  have hinner_u0_a1 : |⟪u0, a1⟫| < 2 / 3 := by
    have h1 : |⟪u0, a1⟫| = |⟪a0, a1⟫| / ‖a0‖ := by
      dsimp only [u0]
      rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_inv,
        abs_of_pos (norm_pos_iff.mpr ha0_ne), inv_mul_eq_div]
    rw [h1, div_lt_iff₀ (norm_pos_iff.mpr ha0_ne)]
    linarith
  have hb1_sq : ‖b1‖ ^ 2 = ‖a1‖ ^ 2 - ⟪u0, a1⟫ ^ 2 := by
    let c : ℝ := ⟪u0, a1⟫
    have h1 : ‖a1 - c • u0‖ ^ 2 = ‖a1‖ ^ 2 - 2 * ⟪a1, c • u0⟫ + ‖c • u0‖ ^ 2 :=
      norm_sub_sq_real a1 (c • u0)
    have h2 : ⟪a1, c • u0⟫ = c * c := by rw [inner_smul_right, real_inner_comm u0 a1]
    have h3 : ‖c • u0‖ ^ 2 = c ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hu0_norm, mul_one, sq_abs]
    change ‖a1 - c • u0‖ ^ 2 = ‖a1‖ ^ 2 - c ^ 2
    rw [h1, h2, h3]; ring
  have hb1_pos : 0 < ‖b1‖ ^ 2 := by
    have hsq1 : (3 / 4 : ℝ) ^ 2 < ‖a1‖ ^ 2 := by nlinarith
    have hsq2 : ⟪u0, a1⟫ ^ 2 < (2 / 3 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]; exact hinner_u0_a1)
    nlinarith
  have hb1_ne : b1 ≠ 0 := fun h => by rw [h, norm_zero] at hb1_pos; norm_num at hb1_pos
  have hu1_norm : ‖(manKatoStep T f y (v₀, v₁)).2‖ = 1 := by
    change ‖‖b1‖⁻¹ • b1‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hb1_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb1_ne)]
  have hu01 : ⟪(manKatoStep T f y (v₀, v₁)).1, (manKatoStep T f y (v₀, v₁)).2⟫ = 0 := by
    change ⟪u0, ‖b1‖⁻¹ • b1⟫ = 0
    dsimp only [b1]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu0_norm]
    ring
  have hPu0 : T.P_tan (f y) u0 = u0 := by
    dsimp only [u0]; rw [map_smul, hPa0]
  have hPu1 : T.P_tan (f y) (manKatoStep T f y (v₀, v₁)).2 = (manKatoStep T f y (v₀, v₁)).2 := by
    change T.P_tan (f y) (‖b1‖⁻¹ • b1) = ‖b1‖⁻¹ • b1
    dsimp only [b1]
    rw [map_smul, map_sub, map_smul, hPa1, hPu0]
  have ht0_u0 : ⟪manTan0 (T.Φ ∘ f) y, u0⟫ = 0 := by dsimp only [u0]; rw [inner_smul_right, hp00, mul_zero]
  have ht1_u0 : ⟪manTan1 (T.Φ ∘ f) y, u0⟫ = 0 := by dsimp only [u0]; rw [inner_smul_right, hp01, mul_zero]
  have ht0_u1 : ⟪manTan0 (T.Φ ∘ f) y, (manKatoStep T f y (v₀, v₁)).2⟫ = 0 := by
    change ⟪manTan0 (T.Φ ∘ f) y, ‖b1‖⁻¹ • b1⟫ = 0
    dsimp only [b1]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hp10, ht0_u0]; ring
  have ht1_u1 : ⟪manTan1 (T.Φ ∘ f) y, (manKatoStep T f y (v₀, v₁)).2⟫ = 0 := by
    change ⟪manTan1 (T.Φ ∘ f) y, ‖b1‖⁻¹ • b1⟫ = 0
    dsimp only [b1]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hp11, ht1_u0]; ring
  exact ⟨ha0_ne, hb1_ne, hu0_norm, hu1_norm, hu01, hPu0, hPu1, ht0_u0, ht1_u0, ht0_u1, ht1_u1⟩

/-- Existence of an initial orthonormal 2-frame `(w₀, w₁)` in `Im(T.P_tan p) ∩ span{t₀, t₁}ᗮ`! -/
private lemma exists_initial_manifold_normal_basis {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) {p : M} (hp : p ∈ T.U₀) (t₀ t₁ : Euc T.N) :
    ∃ w₀ w₁ : Euc T.N,
      ‖w₀‖ = 1 ∧ ‖w₁‖ = 1 ∧ ⟪w₀, w₁⟫ = 0 ∧
      T.P_tan p w₀ = w₀ ∧ T.P_tan p w₁ = w₁ ∧
      ⟪t₀, w₀⟫ = 0 ∧ ⟪t₁, w₀⟫ = 0 ∧ ⟪t₀, w₁⟫ = 0 ∧ ⟪t₁, w₁⟫ = 0 := by
  let e := chartAt Euc4 p
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
  have hsrc : p ∈ e.source := mem_chart_source Euc4 p
  let A₀ : Euc4 →L[ℝ] Euc T.N := fderiv ℝ (T.Φ ∘ e.symm) (e p)
  have hA₀_inj : Function.Injective A₀ := T.immersion_Φ p hp e he hsrc
  let V : Submodule ℝ (Euc T.N) := LinearMap.range A₀.toLinearMap
  have hV_dim : Module.finrank ℝ V = 4 := by
    have h1 := LinearMap.finrank_range_of_inj hA₀_inj
    simpa [V, finrank_euclideanSpace_fin] using h1
  let S : Submodule ℝ (Euc T.N) := Submodule.span ℝ ({t₀, t₁} : Set (Euc T.N))
  have hS_le : Module.finrank ℝ S ≤ 2 := by
    have hEq : S = Submodule.span ℝ (Set.range ![t₀, t₁]) := by
      dsimp only [S]; congr 1; ext v; simp [or_comm]
    rw [hEq]
    exact (finrank_span_le_card (Set.range ![t₀, t₁])).trans (by
      simpa using Fintype.card_range_le ![t₀, t₁])
  have hS_orth : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = T.N := by
    have := Submodule.finrank_add_finrank_orthogonal S
    simpa [finrank_euclideanSpace_fin] using this
  have hsup_le : Module.finrank ℝ (V ⊔ Sᗮ : Submodule ℝ (Euc T.N)) ≤ T.N := by
    have := Submodule.finrank_le (V ⊔ Sᗮ)
    simpa [finrank_euclideanSpace_fin] using this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V Sᗮ
  have hinf_ge : 2 ≤ Module.finrank ℝ (V ⊓ Sᗮ : Submodule ℝ (Euc T.N)) := by omega
  let b := stdOrthonormalBasis ℝ (V ⊓ Sᗮ : Submodule ℝ (Euc T.N))
  let w₀ : Euc T.N := (b ⟨0, by omega⟩).1
  let w₁ : Euc T.N := (b ⟨1, by omega⟩).1
  have hw_P : ∀ i : Fin (Module.finrank ℝ (V ⊓ Sᗮ : Submodule ℝ (Euc T.N))),
      T.P_tan p (b i).1 = (b i).1 := by
    intro i
    rcases (b i).2.1 with ⟨u, hu⟩
    rw [T.P_tan_eq_chart p hp e he hsrc]
    have hu' : A₀ u = (b i).1 := hu
    rw [← hu']
    exact orthoProjOfInj_apply_mem hA₀_inj u
  have hw_orth : ∀ i : Fin (Module.finrank ℝ (V ⊓ Sᗮ : Submodule ℝ (Euc T.N))),
      ⟪t₀, (b i).1⟫ = 0 ∧ ⟪t₁, (b i).1⟫ = 0 := by
    intro i
    have hmem : (b i).1 ∈ Sᗮ := (b i).2.2
    rw [Submodule.mem_orthogonal] at hmem
    exact ⟨hmem t₀ (Submodule.subset_span (by simp)), hmem t₁ (Submodule.subset_span (by simp))⟩
  have h0_norm : ‖w₀‖ = 1 := b.orthonormal.1 ⟨0, by omega⟩
  have h1_norm : ‖w₁‖ = 1 := b.orthonormal.1 ⟨1, by omega⟩
  have h01 : ⟪w₀, w₁⟫ = 0 := by
    have hne : (⟨0, by omega⟩ : Fin (Module.finrank ℝ (V ⊓ Sᗮ : Submodule ℝ (Euc T.N)))) ≠ ⟨1, by omega⟩ := by
      intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    exact b.orthonormal.2 hne
  exact ⟨w₀, w₁, h0_norm, h1_norm, h01,
    hw_P ⟨0, by omega⟩, hw_P ⟨1, by omega⟩,
    (hw_orth ⟨0, by omega⟩).1, (hw_orth ⟨0, by omega⟩).2,
    (hw_orth ⟨1, by omega⟩).1, (hw_orth ⟨1, by omega⟩).2⟩

/-- **GLOBAL `C^∞` ORTHONORMAL NORMAL 2-FRAME THEOREM ON ANY SMOOTH 4-MANIFOLD `M`
(`exists_manifold_normal_frame_2_4`)**:
For ANY smooth metrizable 4-manifold `M`, ANY `CompactSubmanifoldTube 4 M (f '' closedBall 0 1)`,
and ANY `C^∞` immersion `f : U ⊆ Euc 2 → M` (`closedBall 0 1 ⊆ U`), unconditionally constructs
`R > 1` (`closedBall 0 R ⊆ U ∩ f⁻¹ T.U₁`) and a global **`C^∞` orthonormal normal 2-frame**
`ν₀, ν₁ : Euc 2 → Euc T.N` (`ContDiffOn ℝ ∞` on `Metric.ball 0 R`) tangent to `Φ(M)` and
orthogonal to `D(Φ ∘ f)` at EVERY point `x ∈ Metric.ball 0 R`! -/
theorem exists_manifold_normal_frame_2_4
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc 2 → M} {U : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (himm : ∀ x ∈ U, IsManifoldImmersionAt 2 4 f x)
    (hD2 : Metric.closedBall (0 : Euc 2) 1 ⊆ U)
    (T : CompactSubmanifoldTube 4 M (f '' Metric.closedBall (0 : Euc 2) 1)) :
    ∃ (R : ℝ) (ν₀ ν₁ : Euc 2 → Euc T.N),
      1 < R ∧ Metric.closedBall (0 : Euc 2) R ⊆ U ∩ f ⁻¹' T.U₁ ∧
      ContDiffOn ℝ ∞ ν₀ (Metric.ball (0 : Euc 2) R) ∧
      ContDiffOn ℝ ∞ ν₁ (Metric.ball (0 : Euc 2) R) ∧
      (∀ x ∈ Metric.ball (0 : Euc 2) R,
        ‖ν₀ x‖ = 1 ∧ ‖ν₁ x‖ = 1 ∧ ⟪ν₀ x, ν₁ x⟫ = 0 ∧
        T.P_tan (f x) (ν₀ x) = ν₀ x ∧ T.P_tan (f x) (ν₁ x) = ν₁ x ∧
        ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) x h, ν₀ x⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ f) x h, ν₁ x⟫ = 0) := by
  classical
  let U' : Set (Euc 2) := U ∩ f ⁻¹' T.U₁
  have hU'_open : IsOpen U' := hf.continuousOn.isOpen_inter_preimage hU T.isOpen_U₁
  have hD2_U' : Metric.closedBall (0 : Euc 2) 1 ⊆ U' := fun x hx =>
    ⟨hD2 hx, T.K_subset_U₁ ⟨x, hx, rfl⟩⟩
  -- Step 1: Enlarge `closedBall 0 1` to `closedBall 0 R ⊆ U'` (`1 < R`).
  have hmargin : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, Metric.ball x δ ⊆ U' := by
    have hrad : ∀ x : Euc 2, ∃ r : ℝ, 0 < r ∧ (x ∈ Metric.closedBall 0 1 → Metric.ball x (2 * r) ⊆ U') := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : Euc 2) 1
      · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU'_open x (hD2_U' hx)
        exact ⟨r / 2, half_pos hr_pos, fun _ => by simpa [mul_div_cancel₀] using hr_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
    choose r hr_pos hr_sub using hrad
    have hcov : Metric.closedBall (0 : Euc 2) 1 ⊆ ⋃ x ∈ Metric.closedBall (0 : Euc 2) 1, Metric.ball x (r x) :=
      fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos x)⟩
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : Euc 2) 1).elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) hcov
    have hs_ne : s.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov (Metric.mem_closedBall_self zero_le_one)) with ⟨x, hx, _⟩
      exact ⟨x, hx⟩
    let sFin : Finset (Euc 2) := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by
      rcases hs_ne with ⟨x, hx⟩; exact ⟨x, hs_fin.mem_toFinset.mpr hx⟩
    let δ := sFin.inf' hsFin_ne r
    refine ⟨δ, (Finset.lt_inf'_iff hsFin_ne).mpr fun x _ => hr_pos x, fun x hx y hy => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨c, hcs, hxc⟩
    have hδc : δ ≤ r c := Finset.inf'_le r (hs_fin.mem_toFinset.mpr hcs)
    have hyc : y ∈ Metric.ball c (2 * r c) := by
      rw [Metric.mem_ball] at hy hxc ⊢
      calc dist y c ≤ dist y x + dist x c := dist_triangle _ _ _
        _ < δ + r c := add_lt_add hy hxc
        _ ≤ 2 * r c := by linarith
    exact hr_sub c (hs_sub hcs) hyc
  obtain ⟨δ_U, hδ_U_pos, hδ_U⟩ := hmargin
  let R : ℝ := 1 + δ_U / 2
  have hR_gt1 : 1 < R := by dsimp only [R]; linarith
  have hR_sub : Metric.closedBall (0 : Euc 2) R ⊆ U' := by
    intro x hx
    by_cases h1 : ‖x‖ ≤ 1
    · exact hD2_U' (mem_closedBall_zero_iff.mpr h1)
    · push Not at h1
      let y : Euc 2 := ‖x‖⁻¹ • x
      have hy1 : y ∈ Metric.closedBall (0 : Euc 2) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
      have hxy : x ∈ Metric.ball y δ_U := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x - y = (1 - ‖x‖⁻¹) • x := by dsimp only [y]; rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have hinv : ‖x‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
        rw [abs_of_pos (by linarith), sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
        dsimp only [R] at hxR; linarith
      exact hδ_U y hy1 hxy
  -- Step 2: Smoothness of `g = T.Φ ∘ f`, `T.P_tan ∘ f`, `manTan0 g`, `manTan1 g` on `U'`.
  let g : Euc 2 → Euc T.N := T.Φ ∘ f
  have hg_sm : ContDiffOn ℝ ∞ g U' :=
    contMDiffOn_iff_contDiffOn.mp (T.contMDiff_Φ.comp_contMDiffOn (hf.mono Set.inter_subset_left))
  have hg_imm : ∀ x ∈ U', Function.Injective (fderiv ℝ g x) := fun x hx =>
    (comp_tube_immersion_props T (hf.contMDiffAt (hU.mem_nhds hx.1))
      (T.U₁_subset_U₀ hx.2) (himm x hx.1)).1
  have hP_sm : ContDiffOn ℝ ∞ (fun x => T.P_tan (f x)) U' :=
    contMDiffOn_iff_contDiffOn.mp
      (T.contMDiffOn_P_tan.comp (hf.mono Set.inter_subset_left) (fun _ hx => T.U₁_subset_U₀ hx.2))
  obtain ⟨ht0_sm, ht1_sm⟩ := manTan_contDiffOn hU'_open hg_sm hg_imm
  -- Step 3: Uniform continuity on compact `closedBall 0 R` gives `N ≥ 1` keeping perturbation `< 1/5 < 1/4`.
  have hP_uc : UniformContinuousOn (fun x => T.P_tan (f x)) (Metric.closedBall (0 : Euc 2) R) :=
    (isCompact_closedBall (0 : Euc 2) R).uniformContinuousOn_of_continuous (hP_sm.continuousOn.mono hR_sub)
  have ht0_uc : UniformContinuousOn (manTan0 g) (Metric.closedBall (0 : Euc 2) R) :=
    (isCompact_closedBall (0 : Euc 2) R).uniformContinuousOn_of_continuous (ht0_sm.continuousOn.mono hR_sub)
  have ht1_uc : UniformContinuousOn (manTan1 g) (Metric.closedBall (0 : Euc 2) R) :=
    (isCompact_closedBall (0 : Euc 2) R).uniformContinuousOn_of_continuous (ht1_sm.continuousOn.mono hR_sub)
  obtain ⟨δP, hδP_pos, hδP⟩ := Metric.uniformContinuousOn_iff.mp hP_uc (1 / 25) (by norm_num)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp ht0_uc (1 / 25) (by norm_num)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp ht1_uc (1 / 25) (by norm_num)
  let δ_step : ℝ := min δP (min δ₀ δ₁)
  have hδ_step_pos : 0 < δ_step := lt_min hδP_pos (lt_min hδ₀_pos hδ₁_pos)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (R / δ_step)
  let N : ℕ := max N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_max_right _ _; exact_mod_cast (by omega : 0 < N)
  have hRN_lt : R / (N : ℝ) < δ_step := by
    have hle : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 1
    have hgt : R / δ_step < (N : ℝ) := lt_of_lt_of_le hN0 hle
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hδ_step_pos] at hgt
    linarith
  -- Step 4: Initial orthonormal normal 2-frame `(w₀, w₁)` at `x = 0`.
  have h0U' : (0 : Euc 2) ∈ U' := hD2_U' (Metric.mem_closedBall_self zero_le_one)
  obtain ⟨w₀, w₁, hw0_n, hw1_n, hw01, hPw0, hPw1, htw00, htw01, htw10, htw11⟩ :=
    exists_initial_manifold_normal_basis T (T.U₁_subset_U₀ h0U'.2) (manTan0 g 0) (manTan1 g 0)
  -- Step 5: Discrete `N`-step radial Kato parallel transport on `Metric.ball 0 R`!
  let ray (j : ℕ) (x : Euc 2) : Euc 2 := ((j : ℝ) / (N : ℝ)) • x
  have hray_in_cb : ∀ j ≤ N, ∀ x ∈ Metric.closedBall (0 : Euc 2) R,
      ray j x ∈ Metric.closedBall (0 : Euc 2) R := fun j hj x hx => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    have hj_nn : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg j) hN_pos.le
    have hj_le1 : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hj)
    rw [abs_of_nonneg hj_nn]
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  have hray_in_ball : ∀ j ≤ N, ∀ x ∈ Metric.ball (0 : Euc 2) R,
      ray j x ∈ Metric.ball (0 : Euc 2) R := fun j hj x hx => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    have hj_nn : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg j) hN_pos.le
    have hj_le1 : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hj)
    rw [abs_of_nonneg hj_nn]
    have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
    nlinarith [norm_nonneg x]
  have hray_dist : ∀ j < N, ∀ x ∈ Metric.closedBall (0 : Euc 2) R,
      dist (ray (j + 1) x) (ray j x) < δ_step := fun j _ x hx => by
    rw [dist_eq_norm]
    have hsub : ray (j + 1) x - ray j x = (1 / (N : ℝ)) • x := by
      dsimp only [ray]; rw [← sub_smul]; congr 1
      rw [Nat.cast_succ, add_div, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hN_pos)]
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    calc (1 / (N : ℝ)) * ‖x‖ ≤ (1 / (N : ℝ)) * R :=
          mul_le_mul_of_nonneg_left hxR (one_div_pos.mpr hN_pos).le
      _ = R / (N : ℝ) := by ring
      _ < δ_step := hRN_lt
  let F : ℕ → Euc 2 → Euc T.N × Euc T.N := fun j =>
    Nat.rec (fun _ => (w₀, w₁)) (fun k prev x => manKatoStep T f (ray (k + 1) x) (prev x)) j
  have hF_ind : ∀ j ≤ N,
      ContDiffOn ℝ ∞ (fun x => (F j x).1) (Metric.ball (0 : Euc 2) R) ∧
      ContDiffOn ℝ ∞ (fun x => (F j x).2) (Metric.ball (0 : Euc 2) R) ∧
      ∀ x ∈ Metric.ball (0 : Euc 2) R,
        ‖(F j x).1‖ = 1 ∧ ‖(F j x).2‖ = 1 ∧ ⟪(F j x).1, (F j x).2⟫ = 0 ∧
        T.P_tan (f (ray j x)) (F j x).1 = (F j x).1 ∧
        T.P_tan (f (ray j x)) (F j x).2 = (F j x).2 ∧
        ⟪manTan0 g (ray j x), (F j x).1⟫ = 0 ∧ ⟪manTan1 g (ray j x), (F j x).1⟫ = 0 ∧
        ⟪manTan0 g (ray j x), (F j x).2⟫ = 0 ∧ ⟪manTan1 g (ray j x), (F j x).2⟫ = 0 := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨contDiffOn_const, contDiffOn_const, fun x _ => ?_⟩
      have hr0 : ray 0 x = 0 := by simp [ray]
      rw [hr0]
      exact ⟨hw0_n, hw1_n, hw01, hPw0, hPw1, htw00, htw01, htw10, htw11⟩
    | succ k ih =>
      obtain ⟨hsm0, hsm1, hinv⟩ := ih (Nat.le_of_succ_le hj)
      have hray_sm : ContDiff ℝ ∞ (ray (k + 1)) :=
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Euc 2 => (((k + 1 : ℕ) : ℝ) / (N : ℝ)))).smul contDiff_id
      have hmaps_U' : MapsTo (ray (k + 1)) (Metric.ball (0 : Euc 2) R) U' := fun x hx =>
        hR_sub (Metric.ball_subset_closedBall (hray_in_ball (k + 1) hj x hx))
      have hP_comp : ContDiffOn ℝ ∞ (fun x => T.P_tan (f (ray (k + 1) x))) (Metric.ball (0 : Euc 2) R) :=
        hP_sm.comp hray_sm.contDiffOn hmaps_U'
      have ht0_comp : ContDiffOn ℝ ∞ (fun x => manTan0 g (ray (k + 1) x)) (Metric.ball (0 : Euc 2) R) :=
        ht0_sm.comp hray_sm.contDiffOn hmaps_U'
      have ht1_comp : ContDiffOn ℝ ∞ (fun x => manTan1 g (ray (k + 1) x)) (Metric.ball (0 : Euc 2) R) :=
        ht1_sm.comp hray_sm.contDiffOn hmaps_U'
      have hproj_sm : ∀ (v : Euc 2 → Euc T.N), ContDiffOn ℝ ∞ v (Metric.ball (0 : Euc 2) R) →
          ContDiffOn ℝ ∞ (fun x => manNormalProj T f (ray (k + 1) x) (v x)) (Metric.ball (0 : Euc 2) R) :=
        fun v hv => ((hP_comp.clm_apply hv).sub ((ht0_comp.inner ℝ hv).smul ht0_comp)).sub
          ((ht1_comp.inner ℝ hv).smul ht1_comp)
      have hstep_pt : ∀ x ∈ Metric.ball (0 : Euc 2) R,
          let a0 := manNormalProj T f (ray (k + 1) x) (F k x).1
          let a1 := manNormalProj T f (ray (k + 1) x) (F k x).2
          let u0 := ‖a0‖⁻¹ • a0
          let b1 := a1 - ⟪u0, a1⟫ • u0
          a0 ≠ 0 ∧ b1 ≠ 0 ∧
          ‖(F (k + 1) x).1‖ = 1 ∧ ‖(F (k + 1) x).2‖ = 1 ∧ ⟪(F (k + 1) x).1, (F (k + 1) x).2⟫ = 0 ∧
          T.P_tan (f (ray (k + 1) x)) (F (k + 1) x).1 = (F (k + 1) x).1 ∧
          T.P_tan (f (ray (k + 1) x)) (F (k + 1) x).2 = (F (k + 1) x).2 ∧
          ⟪manTan0 g (ray (k + 1) x), (F (k + 1) x).1⟫ = 0 ∧
          ⟪manTan1 g (ray (k + 1) x), (F (k + 1) x).1⟫ = 0 ∧
          ⟪manTan0 g (ray (k + 1) x), (F (k + 1) x).2⟫ = 0 ∧
          ⟪manTan1 g (ray (k + 1) x), (F (k + 1) x).2⟫ = 0 := by
        intro x hx
        rcases hinv x hx with ⟨hn0, hn1, h01, hPv0, hPv1, ho00, ho01, ho10, ho11⟩
        have hcb_k := hray_in_cb k (Nat.le_of_succ_le hj) x (Metric.ball_subset_closedBall hx)
        have hcb_k1 := hray_in_cb (k + 1) hj x (Metric.ball_subset_closedBall hx)
        have hdist := hray_dist k hj x (Metric.ball_subset_closedBall hx)
        have hdP : ‖T.P_tan (f (ray (k + 1) x)) - T.P_tan (f (ray k x))‖ < 1 / 25 := by
          simpa [dist_eq_norm] using hδP _ hcb_k1 _ hcb_k (lt_of_lt_of_le hdist (min_le_left _ _))
        have hdt0 : ‖manTan0 g (ray (k + 1) x) - manTan0 g (ray k x)‖ < 1 / 25 := by
          simpa [dist_eq_norm] using hδ₀ _ hcb_k1 _ hcb_k
            (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
        have hdt1 : ‖manTan1 g (ray (k + 1) x) - manTan1 g (ray k x)‖ < 1 / 25 := by
          simpa [dist_eq_norm] using hδ₁ _ hcb_k1 _ hcb_k
            (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
        have hP_diff : ∀ v : Euc T.N, ‖v‖ = 1 →
            T.P_tan (f (ray k x)) v = v →
            ⟪manTan0 g (ray k x), v⟫ = 0 → ⟪manTan1 g (ray k x), v⟫ = 0 →
            ‖manNormalProj T f (ray (k + 1) x) v - v‖ < 1 / 4 := by
          intro v hvn hPv hvo0 hvo1
          have hv_eq : manNormalProj T f (ray k x) v = v :=
            manNormalProj_self_of_orth T hPv hvo0 hvo1
          have hle := norm_manNormalProj_sub_le T (hg_imm _ (hR_sub hcb_k1)) (hg_imm _ (hR_sub hcb_k)) v
          rw [hv_eq, hvn, mul_one] at hle
          linarith
        have hU'_k1 := hR_sub hcb_k1
        exact manKatoStep_good T (hf.contMDiffAt (hU.mem_nhds hU'_k1.1))
          (T.U₁_subset_U₀ hU'_k1.2) (himm _ hU'_k1.1) hn0 hn1 h01
          (hP_diff _ hn0 hPv0 ho00 ho01) (hP_diff _ hn1 hPv1 ho10 ho11)
      have ha0_sm := hproj_sm _ hsm0
      have ha1_sm := hproj_sm _ hsm1
      have hu0_sm : ContDiffOn ℝ ∞ (fun x => (F (k + 1) x).1) (Metric.ball (0 : Euc 2) R) :=
        mn_contDiffOn_normalize ha0_sm fun x hx => (hstep_pt x hx).1
      have hb1_sm : ContDiffOn ℝ ∞ (fun x =>
          manNormalProj T f (ray (k + 1) x) (F k x).2 -
            ⟪(F (k + 1) x).1, manNormalProj T f (ray (k + 1) x) (F k x).2⟫ • (F (k + 1) x).1)
          (Metric.ball (0 : Euc 2) R) :=
        ha1_sm.sub ((hu0_sm.inner ℝ ha1_sm).smul hu0_sm)
      have hu1_sm : ContDiffOn ℝ ∞ (fun x => (F (k + 1) x).2) (Metric.ball (0 : Euc 2) R) :=
        mn_contDiffOn_normalize hb1_sm fun x hx => (hstep_pt x hx).2.1
      exact ⟨hu0_sm, hu1_sm, fun x hx => (hstep_pt x hx).2.2⟩
  obtain ⟨hν0_sm, hν1_sm, hν_props⟩ := hF_ind N le_rfl
  let ν₀ : Euc 2 → Euc T.N := fun x => (F N x).1
  let ν₁ : Euc 2 → Euc T.N := fun x => (F N x).2
  have hrayN : ∀ x : Euc 2, ray N x = x := fun x => by
    dsimp only [ray]; rw [div_self hN_pos.ne', one_smul]
  refine ⟨R, ν₀, ν₁, hR_gt1, hR_sub, hν0_sm, hν1_sm, fun x hx => ?_⟩
  rcases hν_props x hx with ⟨hn0, hn1, h01, hP0, hP1, ho00, ho01, ho10, ho11⟩
  rw [hrayN x] at hP0 hP1 ho00 ho01 ho10 ho11
  have hxU' := hR_sub (Metric.ball_subset_closedBall hx)
  have hfx_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f x := hf.contMDiffAt (hU.mem_nhds hxU'.1)
  have horth_df : ∀ h : Euc 2, ⟪fderiv ℝ g x h, ν₀ x⟫ = 0 ∧ ⟪fderiv ℝ g x h, ν₁ x⟫ = 0 := by
    intro h
    have h0 := manNormalProj_self_of_orth T hP0 ho00 ho01
    have h1 := manNormalProj_self_of_orth T hP1 ho10 ho11
    change ⟪fderiv ℝ g x h, (F N x).1⟫ = 0 ∧ ⟪fderiv ℝ g x h, (F N x).2⟫ = 0
    rw [← h0, ← h1]
    exact ⟨(manNormalProj_props T hfx_at (T.U₁_subset_U₀ hxU'.2) (himm x hxU'.1) (ν₀ x)).2.2.2.1 h,
           (manNormalProj_props T hfx_at (T.U₁_subset_U₀ hxU'.2) (himm x hxU'.1) (ν₁ x)).2.2.2.1 h⟩
  exact ⟨hn0, hn1, h01, hP0, hP1, horth_df⟩

/-- **Smooth Normal-Framing Angular Rotation**:
Rotates any smooth orthonormal manifold normal 2-frame `(ν₀, ν₁)` by any smooth angle function
`θ : Euc 2 → ℝ`, preserving `C^∞` regularity, orthonormality, tangency to `T.P_tan (f x)`, and
orthogonality to `D(T.Φ ∘ f)`! -/
def rotateManifoldNormalFrame {N : ℕ} (θ : Euc 2 → ℝ) (ν₀ ν₁ : Euc 2 → Euc N) :
    (Euc 2 → Euc N) × (Euc 2 → Euc N) :=
  (fun x => Real.cos (θ x) • ν₀ x + Real.sin (θ x) • ν₁ x,
   fun x => -(Real.sin (θ x)) • ν₀ x + Real.cos (θ x) • ν₁ x)

theorem rotateManifoldNormalFrame_spec {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube 4 M K) {f : Euc 2 → M} {S : Set (Euc 2)}
    {θ : Euc 2 → ℝ} (hθ : ContDiffOn ℝ ∞ θ S)
    {ν₀ ν₁ : Euc 2 → Euc T.N} (hν₀ : ContDiffOn ℝ ∞ ν₀ S) (hν₁ : ContDiffOn ℝ ∞ ν₁ S)
    (hframe : ∀ x ∈ S,
      ‖ν₀ x‖ = 1 ∧ ‖ν₁ x‖ = 1 ∧ ⟪ν₀ x, ν₁ x⟫ = 0 ∧
      T.P_tan (f x) (ν₀ x) = ν₀ x ∧ T.P_tan (f x) (ν₁ x) = ν₁ x ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) x h, ν₀ x⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ f) x h, ν₁ x⟫ = 0) :
    let rot := rotateManifoldNormalFrame θ ν₀ ν₁
    ContDiffOn ℝ ∞ rot.1 S ∧ ContDiffOn ℝ ∞ rot.2 S ∧
    ∀ x ∈ S,
      ‖rot.1 x‖ = 1 ∧ ‖rot.2 x‖ = 1 ∧ ⟪rot.1 x, rot.2 x⟫ = 0 ∧
      T.P_tan (f x) (rot.1 x) = rot.1 x ∧ T.P_tan (f x) (rot.2 x) = rot.2 x ∧
      ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ f) x h, rot.1 x⟫ = 0 ∧ ⟪fderiv ℝ (T.Φ ∘ f) x h, rot.2 x⟫ = 0 := by
  have hcos : ContDiffOn ℝ ∞ (fun x => Real.cos (θ x)) S := Real.contDiff_cos.comp_contDiffOn hθ
  have hsin : ContDiffOn ℝ ∞ (fun x => Real.sin (θ x)) S := Real.contDiff_sin.comp_contDiffOn hθ
  refine ⟨(hcos.smul hν₀).add (hsin.smul hν₁), (hsin.neg.smul hν₀).add (hcos.smul hν₁), fun x hx => ?_⟩
  rcases hframe x hx with ⟨hn0, hn1, h01, hP0, hP1, horth⟩
  have h10 : ⟪ν₁ x, ν₀ x⟫ = 0 := by rw [real_inner_comm]; exact h01
  have hcs : Real.cos (θ x) ^ 2 + Real.sin (θ x) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ x)
  have hr0_sq : ‖Real.cos (θ x) • ν₀ x + Real.sin (θ x) • ν₁ x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn0, hn1, h01, h10]
    nlinarith
  have hr1_sq : ‖-(Real.sin (θ x)) • ν₀ x + Real.cos (θ x) • ν₁ x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn0, hn1, h01, h10]
    nlinarith
  have hr0 : ‖Real.cos (θ x) • ν₀ x + Real.sin (θ x) • ν₁ x‖ = 1 := by
    nlinarith [norm_nonneg (Real.cos (θ x) • ν₀ x + Real.sin (θ x) • ν₁ x)]
  have hr1 : ‖-(Real.sin (θ x)) • ν₀ x + Real.cos (θ x) • ν₁ x‖ = 1 := by
    nlinarith [norm_nonneg (-(Real.sin (θ x)) • ν₀ x + Real.cos (θ x) • ν₁ x)]
  have hr01 : ⟪Real.cos (θ x) • ν₀ x + Real.sin (θ x) • ν₁ x,
      -(Real.sin (θ x)) • ν₀ x + Real.cos (θ x) • ν₁ x⟫ = 0 := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn0, hn1, h01, h10]
    ring
  refine ⟨hr0, hr1, hr01, ?_, ?_, fun h => ?_⟩
  · change T.P_tan (f x) (Real.cos (θ x) • ν₀ x + Real.sin (θ x) • ν₁ x) =
        Real.cos (θ x) • ν₀ x + Real.sin (θ x) • ν₁ x
    rw [map_add, map_smul, map_smul, hP0, hP1]
  · change T.P_tan (f x) (-(Real.sin (θ x)) • ν₀ x + Real.cos (θ x) • ν₁ x) =
        -(Real.sin (θ x)) • ν₀ x + Real.cos (θ x) • ν₁ x
    rw [map_add, map_smul, map_smul, hP0, hP1]
  · rcases horth h with ⟨ho0, ho1⟩
    constructor
    · change ⟪fderiv ℝ (T.Φ ∘ f) x h, Real.cos (θ x) • ν₀ x + Real.sin (θ x) • ν₁ x⟫ = 0
      rw [inner_add_right, inner_smul_right, inner_smul_right, ho0, ho1]; ring
    · change ⟪fderiv ℝ (T.Φ ∘ f) x h, -(Real.sin (θ x)) • ν₀ x + Real.cos (θ x) • ν₁ x⟫ = 0
      rw [inner_add_right, inner_smul_right, inner_smul_right, ho0, ho1]; ring

end ManifoldNormalFrame

/-! ## Part 2 — Global `C^∞` Manifold Tubular Framing & `CInfFramedDisc` Builder -/

section ManifoldTubularFraming

/-- Explicit globally `C^∞` radial squashing map `Euc 2 → Metric.ball 0 r₂` (`0 < r₁ < r₂`) that
equals the **IDENTITY** identically on `Metric.closedBall 0 r₁`! -/
def radialBallSquash (r₁ r₂ : ℝ) (x : Euc 2) : Euc 2 :=
  let a : ℝ := r₁ ^ 2
  let b : ℝ := (r₁ ^ 2 + r₂ ^ 2) / 2
  let t : ℝ := ‖x‖ ^ 2
  let φ : ℝ := Real.smoothTransition ((t - a) / (b - a))
  (1 / Real.sqrt (1 + φ * (t / b))) • x

lemma radialBallSquash_eq_self {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {x : Euc 2} (hx : x ∈ Metric.closedBall (0 : Euc 2) r₁) :
    radialBallSquash r₁ r₂ x = x := by
  unfold radialBallSquash
  dsimp only
  have hsq_lt : r₁ ^ 2 < r₂ ^ 2 := by nlinarith
  have hb_sub : 0 < (r₁ ^ 2 + r₂ ^ 2) / 2 - r₁ ^ 2 := by linarith
  have hx_le : ‖x‖ ≤ r₁ := mem_closedBall_zero_iff.mp hx
  have ht_le : ‖x‖ ^ 2 ≤ r₁ ^ 2 := by nlinarith [norm_nonneg x]
  have harg : (‖x‖ ^ 2 - r₁ ^ 2) / ((r₁ ^ 2 + r₂ ^ 2) / 2 - r₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hb_sub.le
  rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul, add_zero, Real.sqrt_one, div_one, one_smul]

lemma radialBallSquash_mem_ball {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (x : Euc 2) :
    radialBallSquash r₁ r₂ x ∈ Metric.ball (0 : Euc 2) r₂ := by
  rw [mem_ball_zero_iff]
  unfold radialBallSquash
  dsimp only
  let a : ℝ := r₁ ^ 2
  let b : ℝ := (r₁ ^ 2 + r₂ ^ 2) / 2
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hsq_lt : a < r₂ ^ 2 := by dsimp [a]; nlinarith
  have ha_lt_b : a < b := by dsimp [a, b]; linarith
  have hb_lt_r2 : b < r₂ ^ 2 := by dsimp [b]; linarith
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let t : ℝ := ‖x‖ ^ 2
  let φ : ℝ := Real.smoothTransition ((t - a) / (b - a))
  have hφ0 : 0 ≤ φ := Real.smoothTransition.nonneg _
  have hden_ge1 : 1 ≤ 1 + φ * (t / b) := by
    have : 0 ≤ φ * (t / b) := mul_nonneg hφ0 (div_nonneg (sq_nonneg _) hb_pos.le)
    linarith
  have hsq_pos : 0 < Real.sqrt (1 + φ * (t / b)) := Real.sqrt_pos.mpr (by linarith)
  have hnorm_sq : ‖(1 / Real.sqrt (1 + φ * (t / b))) • x‖ ^ 2 = t / (1 + φ * (t / b)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsq_pos), mul_pow,
      one_div, inv_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + φ * (t / b)), inv_mul_eq_div]
  have hlt_sq : ‖(1 / Real.sqrt (1 + φ * (t / b))) • x‖ ^ 2 < r₂ ^ 2 := by
    rw [hnorm_sq]
    by_cases htb : t ≤ b
    · calc t / (1 + φ * (t / b)) ≤ t / 1 :=
            div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hden_ge1
        _ = t := div_one t
        _ ≤ b := htb
        _ < r₂ ^ 2 := hb_lt_r2
    · push Not at htb
      have harg : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
      have hφ1 : φ = 1 := Real.smoothTransition.one_of_one_le harg
      rw [hφ1, one_mul]
      have hden_pos : 0 < 1 + t / b := by positivity
      have hlt_b : t / (1 + t / b) < b := by
        rw [div_lt_iff₀ hden_pos]
        have heq : b * (1 + t / b) = b + t := by field_simp [hb_pos.ne']
        linarith
      exact hlt_b.trans hb_lt_r2
  change ‖(1 / Real.sqrt (1 + φ * (t / b))) • x‖ < r₂
  nlinarith [norm_nonneg ((1 / Real.sqrt (1 + φ * (t / b))) • x)]

lemma contDiff_radialBallSquash {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr : r₁ < r₂) :
    ContDiff ℝ ∞ (radialBallSquash r₁ r₂) := by
  let a : ℝ := r₁ ^ 2
  let b : ℝ := (r₁ ^ 2 + r₂ ^ 2) / 2
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have ht_sm : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x‖ ^ 2) := by
    have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => x 0 ^ 2 + x 1 ^ 2 := by
      funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2)
  have hφ_sm : ContDiff ℝ ∞ (fun x : Euc 2 => Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a))) :=
    Real.smoothTransition.contDiff.comp ((ht_sm.sub contDiff_const).div_const (b - a))
  have hden_sm : ContDiff ℝ ∞ (fun x : Euc 2 =>
      1 + Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a)) * (‖x‖ ^ 2 / b)) :=
    contDiff_const.add (hφ_sm.mul (ht_sm.div_const b))
  have hden_ne : ∀ x : Euc 2,
      1 + Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a)) * (‖x‖ ^ 2 / b) ≠ 0 := fun x => by
    have hnn : 0 ≤ Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a)) * (‖x‖ ^ 2 / b) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg (sq_nonneg _) hb_pos.le)
    linarith
  have hsqrt_sm := hden_sm.sqrt hden_ne
  have hsqrt_ne : ∀ x : Euc 2,
      Real.sqrt (1 + Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a)) * (‖x‖ ^ 2 / b)) ≠ 0 := fun x => by
    have hnn : 0 ≤ Real.smoothTransition ((‖x‖ ^ 2 - a) / (b - a)) * (‖x‖ ^ 2 / b) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg (sq_nonneg _) hb_pos.le)
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  exact (contDiff_const.div hsqrt_sm hsqrt_ne).smul contDiff_id

private lemma projLeft_handleToEuc4 (p : StandardHandle) :
    projLeft (rfl : 2 + 2 = 4) (handleToEuc4 p) = p.1.1 := by
  ext i; fin_cases i <;> rfl

private lemma projRight_handleToEuc4 (p : StandardHandle) :
    projRight (rfl : 2 + 2 = 4) (handleToEuc4 p) = p.2.1 := by
  ext i; fin_cases i <;> rfl

/-- `ContinuousOn` version of `Smooth4DApproximation.exists_c0_margin_preserve_hasControlDiameter`:
preserves `HasControlDiameter r δ` under sufficiently small `C^0` perturbations on any compact
subset `C` where `f` is continuous! -/
private lemma exists_c0_margin_preserve_hasControlDiameter_on
    {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {C : Set X} (hC : IsCompact C) {f : X → M} (hf : ContinuousOn f C)
    (hsmall : HasControlDiameter r δ (f '' C)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : X → M,
      (∀ x ∈ C, dist (g x) (f x) < ε) → HasControlDiameter r δ (g '' C) := by
  classical
  by_cases hCne : C.Nonempty
  · have hCC_cpt : IsCompact (C ×ˢ C) := hC.prod hC
    let gap : X × X → ℝ := fun p => δ (r (f p.1)) - dist (r (f p.1)) (r (f p.2))
    have hgap_cont : ContinuousOn gap (C ×ˢ C) := by
      have hf1 : ContinuousOn (fun p : X × X => f p.1) (C ×ˢ C) :=
        hf.comp continuousOn_fst (fun _ hp => hp.1)
      have hf2 : ContinuousOn (fun p : X × X => f p.2) (C ×ˢ C) :=
        hf.comp continuousOn_snd (fun _ hp => hp.2)
      have h1 : ContinuousOn (fun p : X × X => δ (r (f p.1))) (C ×ˢ C) :=
        (δ.continuous_toFun.comp hr).comp_continuousOn hf1
      have h2 : ContinuousOn (fun p : X × X => dist (r (f p.1)) (r (f p.2))) (C ×ˢ C) :=
        continuous_dist.comp_continuousOn ((hr.comp_continuousOn hf1).prodMk (hr.comp_continuousOn hf2))
      exact h1.sub h2
    have hgap_pos : ∀ p ∈ C ×ˢ C, 0 < gap p := fun p hp =>
      sub_pos.mpr (hsmall (f p.1) ⟨p.1, hp.1, rfl⟩ (f p.2) ⟨p.2, hp.2, rfl⟩)
    obtain ⟨p₀, hp₀, hp₀_min⟩ := hCC_cpt.exists_isMinOn (hCne.prod hCne) hgap_cont
    let η : ℝ := gap p₀
    have hη_pos : 0 < η := hgap_pos p₀ hp₀
    have himg_cpt : IsCompact (f '' C) := hC.image_of_continuousOn hf
    have hrad : ∀ y : M, ∃ ρ : ℝ, 0 < ρ ∧
        (y ∈ f '' C → ∀ z : M, dist z y < 2 * ρ →
          dist (r z) (r y) < η / 6 ∧ |δ (r z) - δ (r y)| < η / 6) := by
      intro y
      by_cases hy : y ∈ f '' C
      · obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousAt_iff.mp (hr.continuousAt (x := y))
          (η / 6) (by linarith)
        obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousAt_iff.mp
          ((δ.continuous_toFun.comp hr).continuousAt (x := y)) (η / 6) (by linarith)
        refine ⟨min ρ₁ ρ₂ / 2, by positivity, fun _ z hz => ⟨?_, ?_⟩⟩
        · exact hρ₁ (lt_of_lt_of_le hz (by linarith [min_le_left ρ₁ ρ₂]))
        · simpa [Real.dist_eq] using hρ₂ (lt_of_lt_of_le hz (by linarith [min_le_right ρ₁ ρ₂]))
      · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
    choose ρ hρ_pos hρ_prop using hrad
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := himg_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun y hy => mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hρ_pos y)⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hCne
      rcases mem_iUnion₂.mp (hs_cov ⟨x₀, hx₀, rfl⟩) with ⟨y, hy, _⟩
      exact ⟨y, hy⟩
    let sFin : Finset M := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨y, hy⟩; exact ⟨y, hs_fin.mem_toFinset.mpr hy⟩
    let ε : ℝ := sFin.inf' hsFin_ne ρ
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hsFin_ne).mpr fun y _ => hρ_pos y
    have hε_bound : ∀ x ∈ C, ∀ z : M, dist z (f x) < ε →
        dist (r z) (r (f x)) < η / 3 ∧ |δ (r z) - δ (r (f x))| < η / 3 := by
      intro x hx z hz
      rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨y, hys, hdist_y⟩
      have hε_le : ε ≤ ρ y := Finset.inf'_le ρ (hs_fin.mem_toFinset.mpr hys)
      have hz_2 : dist z y < 2 * ρ y := by
        calc dist z y ≤ dist z (f x) + dist (f x) y := dist_triangle _ _ _
          _ < ε + ρ y := add_lt_add hz hdist_y
          _ ≤ 2 * ρ y := by linarith
      have hfx_2 : dist (f x) y < 2 * ρ y := lt_of_lt_of_le hdist_y (by linarith [hρ_pos y])
      have hpz := hρ_prop y (hs_sub hys) z hz_2
      have hpf := hρ_prop y (hs_sub hys) (f x) hfx_2
      constructor
      · calc dist (r z) (r (f x))
            ≤ dist (r z) (r y) + dist (r y) (r (f x)) := dist_triangle _ _ _
          _ = dist (r z) (r y) + dist (r (f x)) (r y) := by rw [dist_comm (r y)]
          _ < η / 6 + η / 6 := add_lt_add hpz.1 hpf.1
          _ = η / 3 := by ring
      · have hsplit : δ (r z) - δ (r (f x)) = (δ (r z) - δ (r y)) - (δ (r (f x)) - δ (r y)) := by ring
        rw [hsplit]
        calc |(δ (r z) - δ (r y)) - (δ (r (f x)) - δ (r y))|
            ≤ |δ (r z) - δ (r y)| + |δ (r (f x)) - δ (r y)| := abs_sub _ _
          _ < η / 6 + η / 6 := add_lt_add hpz.2 hpf.2
          _ = η / 3 := by ring
    refine ⟨ε, hε_pos, fun g hg => ?_⟩
    rintro _ ⟨x, hxC, rfl⟩ _ ⟨y, hyC, rfl⟩
    have hbx := hε_bound x hxC (g x) (hg x hxC)
    have hby := hε_bound y hyC (g y) (hg y hyC)
    have hgap_xy : η ≤ δ (r (f x)) - dist (r (f x)) (r (f y)) :=
      hp₀_min (Set.mk_mem_prod hxC hyC)
    have htri : dist (r (g x)) (r (g y)) ≤
        dist (r (g x)) (r (f x)) + dist (r (f x)) (r (f y)) + dist (r (f y)) (r (g y)) :=
      (dist_triangle _ (r (f y)) _).trans (add_le_add (dist_triangle _ (r (f x)) _) le_rfl)
    have hcomm : dist (r (f y)) (r (g y)) = dist (r (g y)) (r (f y)) := dist_comm _ _
    have habs_x := (abs_lt.mp hbx.2).1
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hCne
    refine ⟨1, zero_lt_one, fun g _ => ?_⟩
    rintro _ ⟨x, hx, _⟩
    rw [hCne] at hx; exact False.elim hx

/-- **Global `C^∞` Manifold Tubular Framing Immersion Theorem
(`exists_manifold_tubular_framing_of_immersion_2_4`)**:
For ANY smooth metrizable 4-manifold `M`, ANY `C^∞` immersion `f : U ⊆ Euc 2 → M`
(`Metric.closedBall 0 1 ⊆ U`), ANY open neighborhood `Ω ⊇ f '' Metric.closedBall 0 1`, and ANY
control `(r, δ)` with `HasControlDiameter r δ (f '' Metric.closedBall 0 1)`, unconditionally builds
a **GLOBALLY `C^∞` map `E : Euc4 → M`** (`ContMDiff ∞` on ALL of `Euc4`) such that:
1. `∀ x : ClosedD2, E (handleToEuc4 (x, ⟨0, ...⟩)) = f x.1` (exact core agreement!),
2. `E '' (handleToEuc4 '' Set.univ) ⊆ Ω` and `HasControlDiameter r δ (E '' (handleToEuc4 '' Set.univ))`,
3. At EVERY `p : StandardHandle`, `E` has **BIJECTIVE** chart differential in some maximal-atlas chart,
4. Whenever `Set.InjOn f (Metric.sphere 0 1)`, `E` is **INJECTIVE** on `handleToEuc4 '' attachingRegion`! -/
theorem exists_manifold_tubular_framing_of_immersion_2_4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_ctrl : ControlRadius}
    {f : Euc 2 → M} {U : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (himm : ∀ x ∈ U, IsManifoldImmersionAt 2 4 f x)
    (hD2 : Metric.closedBall (0 : Euc 2) 1 ⊆ U)
    {Ω : Set M} (hΩ : IsOpen Ω) (hfΩ : f '' Metric.closedBall (0 : Euc 2) 1 ⊆ Ω)
    (hf_small : HasControlDiameter r δ_ctrl (f '' Metric.closedBall (0 : Euc 2) 1)) :
    ∃ E : Euc4 → M,
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E ∧
      (∀ x : ClosedD2, E (handleToEuc4 (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)) = f x.1) ∧
      E '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ Ω ∧
      HasControlDiameter r δ_ctrl (E '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) ∧
      (∀ p : StandardHandle,
        ∃ e : OpenPartialHomeomorph M Euc4,
          e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
          E (handleToEuc4 p) ∈ e.source ∧
          Function.Bijective (fderiv ℝ (e ∘ E) (handleToEuc4 p))) ∧
      (Set.InjOn f (Metric.sphere (0 : Euc 2) 1) →
        Set.InjOn E (handleToEuc4 '' attachingRegion)) := by
  classical
  have : Nonempty M := ⟨f 0⟩
  have hK_cpt : IsCompact (f '' Metric.closedBall (0 : Euc 2) 1) :=
    (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn (hf.continuousOn.mono hD2)
  obtain ⟨T⟩ := exists_compactSubmanifoldTube (n := 4) (M := M) hK_cpt
  obtain ⟨R, ν₀, ν₁, hR_gt1, hR_sub, hν0_sm, hν1_sm, hν_props⟩ :=
    exists_manifold_normal_frame_2_4 hU hf himm hD2 T
  let R₁ : ℝ := (1 + R) / 2
  have hR₁_gt1 : 1 < R₁ := by dsimp [R₁]; linarith
  have hR₁_ltR : R₁ < R := by dsimp [R₁]; linarith
  have hR₁_pos : 0 < R₁ := by linarith
  let pL : Euc4 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 2 = 4)
  let pR : Euc4 →L[ℝ] Euc 2 := projRight (rfl : 2 + 2 = 4)
  let qL : Euc4 → Euc 2 := fun z => radialBallSquash R₁ R (pL z)
  let qR : Euc4 → Euc 2 := fun z => radialBallSquash (3 / 2) 2 (pR z)
  have hqL_sm : ContDiff ℝ ∞ qL := (contDiff_radialBallSquash hR₁_pos hR₁_ltR).comp pL.contDiff
  have hqR_sm : ContDiff ℝ ∞ qR :=
    (contDiff_radialBallSquash (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)).comp pR.contDiff
  have hqL_ball : ∀ z : Euc4, qL z ∈ Metric.ball (0 : Euc 2) R := fun z =>
    radialBallSquash_mem_ball hR₁_pos hR₁_ltR (pL z)
  have hqR_norm : ∀ z : Euc4, ‖qR z‖ < 2 := fun z =>
    mem_ball_zero_iff.mp (radialBallSquash_mem_ball (by norm_num) (by norm_num) (pR z))
  -- Step 1: Uniform tube thickness `ρ_W > 0` around compact `T.Φ '' (f '' closedBall 0 R)` inside open `T.W`!
  let K_R : Set (Euc T.N) := (T.Φ ∘ f) '' Metric.closedBall (0 : Euc 2) R
  have hKR_cpt : IsCompact K_R :=
    (isCompact_closedBall (0 : Euc 2) R).image_of_continuousOn
      ((T.contMDiff_Φ.continuous.comp_continuousOn (hf.continuousOn.mono (hR_sub.trans Set.inter_subset_left))))
  have hKR_sub_W : K_R ⊆ T.W := by
    rintro _ ⟨x, hx, rfl⟩
    exact T.Φ_U₁_subset_W ⟨f x, (hR_sub hx).2, rfl⟩
  have hrad_W : ∃ ρ_W : ℝ, 0 < ρ_W ∧ ∀ x ∈ Metric.closedBall (0 : Euc 2) R,
      Metric.ball (T.Φ (f x)) ρ_W ⊆ T.W := by
    have hpt : ∀ z : Euc T.N, ∃ r : ℝ, 0 < r ∧ (z ∈ K_R → Metric.ball z (2 * r) ⊆ T.W) := by
      intro z
      by_cases hz : z ∈ K_R
      · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp T.isOpen_W z (hKR_sub_W hz)
        exact ⟨r / 2, half_pos hr_pos, fun _ => by simpa [mul_div_cancel₀] using hr_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hz h)⟩
    choose rad hrad_pos hrad_sub using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hKR_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun z hz => mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (hrad_pos z)⟩)
    have hs_ne : s.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov ⟨0, Metric.mem_closedBall_self (by linarith), rfl⟩) with ⟨z, hz, _⟩
      exact ⟨z, hz⟩
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨z, hz⟩; exact ⟨z, hs_fin.mem_toFinset.mpr hz⟩
    let ρ := sFin.inf' hsFin_ne rad
    refine ⟨ρ, (Finset.lt_inf'_iff hsFin_ne).mpr fun z _ => hrad_pos z, fun x hx w hw => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨c, hcs, hxc⟩
    have hρc : ρ ≤ rad c := Finset.inf'_le rad (hs_fin.mem_toFinset.mpr hcs)
    apply hrad_sub c (hs_sub hcs)
    rw [Metric.mem_ball] at hw hxc ⊢
    calc dist w c ≤ dist w (T.Φ (f x)) + dist (T.Φ (f x)) c := dist_triangle _ _ _
      _ < ρ + rad c := add_lt_add hw hxc
      _ ≤ 2 * rad c := by linarith
  obtain ⟨ρ_W, hρW_pos, hρW_sub⟩ := hrad_W
  -- Unscaled normal exponential on `ball 0 R₁ × ball 0 (ρ_W / 5)`!
  let Φ_exp (s : ℝ) (z : Euc4) : Euc T.N :=
    T.Φ (f (qL z)) + s • ((qR z 0) • ν₀ (qL z) + (qR z 1) • ν₁ (qL z))
  let E_of (s : ℝ) (z : Euc4) : M := T.π (Φ_exp s z)
  have hvec_bound : ∀ z : Euc4, ‖(qR z 0) • ν₀ (qL z) + (qR z 1) • ν₁ (qL z)‖ < 4 := fun z => by
    have hq_lt := hqR_norm z
    have h0 : |qR z 0| ≤ ‖qR z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (qR z) 0
    have h1 : |qR z 1| ≤ ‖qR z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (qR z) 1
    have hn0 : ‖ν₀ (qL z)‖ = 1 := (hν_props (qL z) (hqL_ball z)).1
    have hn1 : ‖ν₁ (qL z)‖ = 1 := (hν_props (qL z) (hqL_ball z)).2.1
    calc ‖(qR z 0) • ν₀ (qL z) + (qR z 1) • ν₁ (qL z)‖
        ≤ ‖(qR z 0) • ν₀ (qL z)‖ + ‖(qR z 1) • ν₁ (qL z)‖ := norm_add_le _ _
      _ = |qR z 0| * 1 + |qR z 1| * 1 := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hn0, hn1]
      _ < 4 := by linarith
  have hΦ_exp_in_W : ∀ s : ℝ, |s| < ρ_W / 4 → ∀ z : Euc4, Φ_exp s z ∈ T.W := by
    intro s hs z
    apply hρW_sub (qL z) (Metric.ball_subset_closedBall (hqL_ball z))
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖T.Φ (f (qL z)) + s • ((qR z 0) • ν₀ (qL z) + (qR z 1) • ν₁ (qL z)) - T.Φ (f (qL z))‖ < ρ_W
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hv := hvec_bound z
    have hnn : 0 ≤ ‖(qR z 0) • ν₀ (qL z) + (qR z 1) • ν₁ (qL z)‖ := norm_nonneg _
    nlinarith [abs_nonneg s]
  -- Smoothness of `Φ_exp s` globally on `Euc4`, hence `E_of s` globally `ContMDiff ∞` for `|s| < ρ_W / 4`!
  have hΦ_exp_sm : ∀ s : ℝ, ContDiff ℝ ∞ (Φ_exp s) := by
    intro s
    have hmaps_R : MapsTo qL Set.univ (Metric.ball (0 : Euc 2) R) := fun z _ => hqL_ball z
    have hg_R : ContDiffOn ℝ ∞ (T.Φ ∘ f) (Metric.ball (0 : Euc 2) R) :=
      contMDiffOn_iff_contDiffOn.mp
        (T.contMDiff_Φ.comp_contMDiffOn (hf.mono (Metric.ball_subset_closedBall.trans (hR_sub.trans Set.inter_subset_left))))
    have h1 : ContDiff ℝ ∞ (fun z : Euc4 => T.Φ (f (qL z))) :=
      contDiffOn_univ.mp (hg_R.comp hqL_sm.contDiffOn hmaps_R)
    have h2 : ContDiff ℝ ∞ (fun z : Euc4 => ν₀ (qL z)) :=
      contDiffOn_univ.mp (hν0_sm.comp hqL_sm.contDiffOn hmaps_R)
    have h3 : ContDiff ℝ ∞ (fun z : Euc4 => ν₁ (qL z)) :=
      contDiffOn_univ.mp (hν1_sm.comp hqL_sm.contDiffOn hmaps_R)
    have hy0 : ContDiff ℝ ∞ (fun z : Euc4 => qR z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hqR_sm
    have hy1 : ContDiff ℝ ∞ (fun z : Euc4 => qR z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hqR_sm
    exact h1.add ((contDiff_const (c := s)).smul ((hy0.smul h2).add (hy1.smul h3)))
  have hE_of_sm : ∀ s : ℝ, |s| < ρ_W / 4 → ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (E_of s) :=
    fun s hs => T.contMDiffOn_π.comp_contMDiff (hΦ_exp_sm s).contMDiff (hΦ_exp_in_W s hs)
  -- Step 2: Unscaled map `E₁(z) = T.π (T.Φ (f (pL z)) + pR z 0 • ν₀ (pL z) + pR z 1 • ν₁ (pL z))`
  -- on `Ω_un := {z | pL z ∈ ball 0 R ∧ ‖pR z‖ < ρ_W / 4}` is a `C^∞` local immersion at every `(x, 0)`!
  let Φ₁ (z : Euc4) : Euc T.N :=
    T.Φ (f (pL z)) + (pR z 0) • ν₀ (pL z) + (pR z 1) • ν₁ (pL z)
  let E₁ (z : Euc4) : M := T.π (Φ₁ z)
  let Ω₁ : Set Euc4 := {z : Euc4 | pL z ∈ Metric.ball (0 : Euc 2) R₁ ∧ ‖pR z‖ < min (ρ_W / 4) (3 / 2)}
  have hΩ₁_open : IsOpen Ω₁ :=
    (Metric.isOpen_ball.preimage pL.continuous).inter
      (isOpen_lt (continuous_norm.comp pR.continuous) continuous_const)
  have hΦ₁_in_W : ∀ z ∈ Ω₁, Φ₁ z ∈ T.W := by
    intro z hz
    have hq_in : pL z ∈ Metric.ball (0 : Euc 2) R := Metric.ball_subset_ball hR₁_ltR.le hz.1
    apply hρW_sub (pL z) (Metric.ball_subset_closedBall hq_in)
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : Φ₁ z - T.Φ (f (pL z)) = (pR z 0) • ν₀ (pL z) + (pR z 1) • ν₁ (pL z) := by
      dsimp only [Φ₁]; abel
    rw [hsub]
    have h0 : |pR z 0| ≤ ‖pR z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pR z) 0
    have h1 : |pR z 1| ≤ ‖pR z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (pR z) 1
    have hn0 : ‖ν₀ (pL z)‖ = 1 := (hν_props (pL z) hq_in).1
    have hn1 : ‖ν₁ (pL z)‖ = 1 := (hν_props (pL z) hq_in).2.1
    have hlt : ‖pR z‖ < ρ_W / 4 := lt_of_lt_of_le hz.2 (min_le_left _ _)
    calc ‖(pR z 0) • ν₀ (pL z) + (pR z 1) • ν₁ (pL z)‖
        ≤ ‖(pR z 0) • ν₀ (pL z)‖ + ‖(pR z 1) • ν₁ (pL z)‖ := norm_add_le _ _
      _ = |pR z 0| * 1 + |pR z 1| * 1 := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hn0, hn1]
      _ < ρ_W := by linarith
  have hΦ₁_sm : ContDiffOn ℝ ∞ Φ₁ Ω₁ := by
    have hmaps_R : MapsTo pL Ω₁ (Metric.ball (0 : Euc 2) R) := fun z hz =>
      Metric.ball_subset_ball hR₁_ltR.le hz.1
    have hg_R : ContDiffOn ℝ ∞ (T.Φ ∘ f) (Metric.ball (0 : Euc 2) R) :=
      contMDiffOn_iff_contDiffOn.mp
        (T.contMDiff_Φ.comp_contMDiffOn (hf.mono (Metric.ball_subset_closedBall.trans (hR_sub.trans Set.inter_subset_left))))
    have h1 := hg_R.comp pL.contDiff.contDiffOn hmaps_R
    have h2 := hν0_sm.comp pL.contDiff.contDiffOn hmaps_R
    have h3 := hν1_sm.comp pL.contDiff.contDiffOn hmaps_R
    have hy0 : ContDiffOn ℝ ∞ (fun z : Euc4 => pR z 0) Ω₁ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp pR.contDiff).contDiffOn
    have hy1 : ContDiffOn ℝ ∞ (fun z : Euc4 => pR z 1) Ω₁ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp pR.contDiff).contDiffOn
    exact (h1.add (hy0.smul h2)).add (hy1.smul h3)
  have hE₁_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E₁ Ω₁ :=
    T.contMDiffOn_π.comp hΦ₁_sm.contMDiffOn hΦ₁_in_W
  -- At every `x ∈ closedBall 0 1`, `E₁` has bijective differential at `(x, 0)` AND is locally injective!
  let z0 (x : Euc 2) : Euc4 := prodEucEquiv (rfl : 2 + 2 = 4) (x, 0)
  have hz0_pL : ∀ x, pL (z0 x) = x := fun x => by simp [z0, pL]
  have hz0_pR : ∀ x, pR (z0 x) = 0 := fun x => by simp [z0, pR]
  have hz0_mem : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, z0 x ∈ Ω₁ := fun x hx => by
    refine ⟨?_, ?_⟩
    · rw [hz0_pL]; exact Metric.closedBall_subset_ball hR₁_gt1 hx
    · rw [hz0_pR, norm_zero]; exact lt_min (by positivity) (by norm_num)
  have hE₁_z0 : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, E₁ (z0 x) = f x := fun x hx => by
    change T.π (T.Φ (f (pL (z0 x))) + (pR (z0 x) 0) • ν₀ (pL (z0 x)) + (pR (z0 x) 1) • ν₁ (pL (z0 x))) = f x
    rw [hz0_pL, hz0_pR]
    simp only [PiLp.zero_apply, zero_smul, add_zero]
    exact T.π_comp_Φ (f x) (hR_sub (Metric.closedBall_subset_closedBall hR_gt1.le hx)).2
  have hE₁_loc : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1,
      ∃ (e : OpenPartialHomeomorph M Euc4) (ρ : ℝ),
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
        0 < ρ ∧
        Metric.ball (z0 x) ρ ⊆ Ω₁ ∧
        (∀ z ∈ Metric.ball (z0 x) ρ, E₁ z ∈ e.source ∧ Function.Bijective (fderiv ℝ (e ∘ E₁) z)) ∧
        Set.InjOn E₁ (Metric.ball (z0 x) ρ) := by
    intro x hx
    let e := chartAt Euc4 (f x)
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f x)
    have hfx_src : f x ∈ e.source := mem_chart_source Euc4 (f x)
    have hxU' := hR_sub (Metric.closedBall_subset_closedBall hR_gt1.le hx)
    have hxR : x ∈ Metric.ball (0 : Euc 2) R := Metric.closedBall_subset_ball hR_gt1 hx
    -- Compute `HasFDerivAt (e ∘ E₁) ... (z0 x)` via `T.tubular_exp_fderiv`!
    obtain ⟨hExp_cd, hExp_tan, _⟩ := T.tubular_exp_fderiv hxU'.2 he hfx_src
    let L_π : Euc T.N →L[ℝ] Euc4 := fderiv ℝ (fun v : Euc T.N => e (T.π (T.Φ (f x) + v))) 0
    let A_e : Euc4 →L[ℝ] Euc T.N := fderiv ℝ (T.Φ ∘ e.symm) (e (f x))
    have hAe_inj : Function.Injective A_e := T.immersion_Φ (f x) (T.U₁_subset_U₀ hxU'.2) e he hfx_src
    -- Derivative of `v(z) := Φ₁ z - T.Φ (f x)` at `z0 x`:
    let D_Φ₁ : Euc4 →L[ℝ] Euc T.N :=
      (fderiv ℝ (T.Φ ∘ f) x).comp pL +
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pR).smulRight (ν₀ x) +
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp pR).smulRight (ν₁ x)
    have hΦ₁_fd : HasFDerivAt (fun z : Euc4 => Φ₁ z - T.Φ (f x)) D_Φ₁ (z0 x) := by
      have hg_R : ContDiffOn ℝ ∞ (T.Φ ∘ f) (Metric.ball (0 : Euc 2) R) :=
        contMDiffOn_iff_contDiffOn.mp
          (T.contMDiff_Φ.comp_contMDiffOn (hf.mono (Metric.ball_subset_closedBall.trans (hR_sub.trans Set.inter_subset_left))))
      have hg_d : DifferentiableAt ℝ (T.Φ ∘ f) x :=
        (hg_R.contDiffAt (Metric.isOpen_ball.mem_nhds hxR)).differentiableAt (by simp)
      have hν0_d : DifferentiableAt ℝ ν₀ x :=
        (hν0_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hxR)).differentiableAt (by simp)
      have hν1_d : DifferentiableAt ℝ ν₁ x :=
        (hν1_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hxR)).differentiableAt (by simp)
      have h1 : HasFDerivAt (fun z : Euc4 => (T.Φ ∘ f) (pL z)) ((fderiv ℝ (T.Φ ∘ f) x).comp pL) (z0 x) := by
        have hg' : HasFDerivAt (T.Φ ∘ f) (fderiv ℝ (T.Φ ∘ f) x) (pL (z0 x)) := by
          rw [hz0_pL]; exact hg_d.hasFDerivAt
        exact hg'.comp (z0 x) pL.hasFDerivAt
      have h2 : HasFDerivAt (fun z : Euc4 => (pR z 0) • ν₀ (pL z))
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pR).smulRight (ν₀ x)) (z0 x) := by
        have hc : HasFDerivAt (fun z : Euc4 => pR z 0) ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pR) (z0 x) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp pR).hasFDerivAt
        have hv : HasFDerivAt (fun z : Euc4 => ν₀ (pL z)) ((fderiv ℝ ν₀ x).comp pL) (z0 x) := by
          have hv' : HasFDerivAt ν₀ (fderiv ℝ ν₀ x) (pL (z0 x)) := by rw [hz0_pL]; exact hν0_d.hasFDerivAt
          exact hv'.comp (z0 x) pL.hasFDerivAt
        have hsm := hc.smul hv
        refine hsm.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w
        simp [hz0_pL, hz0_pR]
      have h3 : HasFDerivAt (fun z : Euc4 => (pR z 1) • ν₁ (pL z))
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp pR).smulRight (ν₁ x)) (z0 x) := by
        have hc : HasFDerivAt (fun z : Euc4 => pR z 1) ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp pR) (z0 x) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp pR).hasFDerivAt
        have hv : HasFDerivAt (fun z : Euc4 => ν₁ (pL z)) ((fderiv ℝ ν₁ x).comp pL) (z0 x) := by
          have hv' : HasFDerivAt ν₁ (fderiv ℝ ν₁ x) (pL (z0 x)) := by rw [hz0_pL]; exact hν1_d.hasFDerivAt
          exact hv'.comp (z0 x) pL.hasFDerivAt
        have hsm := hc.smul hv
        refine hsm.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w
        simp [hz0_pL, hz0_pR]
      exact ((h1.add h2).add h3).sub_const (T.Φ (f x))
    have hE₁_fd : HasFDerivAt (e ∘ E₁) (L_π.comp D_Φ₁) (z0 x) := by
      have h0eq : Φ₁ (z0 x) - T.Φ (f x) = 0 := by
        dsimp only [Φ₁]; rw [hz0_pL, hz0_pR]; simp
      have hExp_at : HasFDerivAt (fun v : Euc T.N => e (T.π (T.Φ (f x) + v))) L_π (Φ₁ (z0 x) - T.Φ (f x)) := by
        rw [h0eq]; exact (hExp_cd.differentiableAt (by simp)).hasFDerivAt
      have hcomp := hExp_at.comp (z0 x) hΦ₁_fd
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      simp [E₁, add_sub_cancel]
    -- Show `L_π.comp D_Φ₁` is bijective (equivalently injective since `dim = 4`)!
    have hbij : Function.Bijective (L_π.comp D_Φ₁) := by
      have hinj : Function.Injective (L_π.comp D_Φ₁) := by
        rw [injective_iff_map_eq_zero]
        intro w hw
        -- First show `D_Φ₁ w ∈ range A_e`, hence `L_π (D_Φ₁ w) = 0 → D_Φ₁ w = 0`!
        obtain ⟨hg_inj, hPdf, _, _⟩ := comp_tube_immersion_props T
          (hf.contMDiffAt (hU.mem_nhds hxU'.1)) (T.U₁_subset_U₀ hxU'.2) (himm x hxU'.1)
        rcases hν_props x hxR with ⟨hn0, hn1, h01, hP0, hP1, horth⟩
        have hP_D : T.P_tan (f x) (D_Φ₁ w) = D_Φ₁ w := by
          change T.P_tan (f x) (fderiv ℝ (T.Φ ∘ f) x (pL w) + (pR w 0) • ν₀ x + (pR w 1) • ν₁ x) =
            fderiv ℝ (T.Φ ∘ f) x (pL w) + (pR w 0) • ν₀ x + (pR w 1) • ν₁ x
          rw [map_add, map_add, map_smul, map_smul, hPdf (pL w), hP0, hP1]
        have hmem_range : D_Φ₁ w ∈ LinearMap.range A_e.toLinearMap := by
          rw [← hP_D, T.P_tan_eq_chart (f x) (T.U₁_subset_U₀ hxU'.2) e he hfx_src]
          exact orthoProjOfInj_mem_range A_e (D_Φ₁ w)
        rcases hmem_range with ⟨u, hu⟩
        have hu' : A_e u = D_Φ₁ w := hu
        have hu0 : u = 0 := by
          have h1 := hExp_tan u
          change L_π (A_e u) = u at h1
          rw [hu', show L_π (D_Φ₁ w) = 0 from hw] at h1
          exact h1.symm
        have hDw0 : D_Φ₁ w = 0 := by rw [← hu', hu0, map_zero]
        change fderiv ℝ (T.Φ ∘ f) x (pL w) + (pR w 0) • ν₀ x + (pR w 1) • ν₁ x = 0 at hDw0
        have hwR0 : pR w 0 = 0 := by
          have h10 : ⟪ν₁ x, ν₀ x⟫ = 0 := by rw [real_inner_comm]; exact h01
          have ho0 : ⟪fderiv ℝ (T.Φ ∘ f) x (pL w), ν₀ x⟫ = 0 := (horth (pL w)).1
          have h := congrArg (fun v : Euc T.N => ⟪v, ν₀ x⟫) hDw0
          simp only [inner_zero_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            ho0, real_inner_self_eq_norm_sq, hn0, h10] at h
          linarith
        have hwR1 : pR w 1 = 0 := by
          have ho1 : ⟪fderiv ℝ (T.Φ ∘ f) x (pL w), ν₁ x⟫ = 0 := (horth (pL w)).2
          have h := congrArg (fun v : Euc T.N => ⟪v, ν₁ x⟫) hDw0
          simp only [inner_zero_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            ho1, real_inner_self_eq_norm_sq, hn1, h01] at h
          linarith
        rw [hwR0, hwR1, zero_smul, zero_smul, add_zero, add_zero] at hDw0
        have hwL : pL w = 0 := (injective_iff_map_eq_zero _).mp hg_inj (pL w) hDw0
        ext i; fin_cases i
        · exact congrArg (fun v : Euc 2 => v 0) hwL
        · exact congrArg (fun v : Euc 2 => v 1) hwL
        · exact hwR0
        · exact hwR1
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    -- Openness of bijectivity + IFT gives a ball `ball (z0 x) ρ` where `E₁` is injective & immersion!
    let V_e : Set Euc4 := Ω₁ ∩ E₁ ⁻¹' e.source
    have hVe_open : IsOpen V_e := hE₁_sm.continuousOn.isOpen_inter_preimage hΩ₁_open e.open_source
    have hz0_Ve : z0 x ∈ V_e := ⟨hz0_mem x hx, by show E₁ (z0 x) ∈ e.source; rw [hE₁_z0 x hx]; exact hfx_src⟩
    have hcomp_cd : ContDiffOn ℝ ∞ (e ∘ E₁) V_e :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he).comp (hE₁_sm.mono Set.inter_subset_left) Set.inter_subset_right)
    have hcomp_at : ContDiffAt ℝ ∞ (e ∘ E₁) (z0 x) := hcomp_cd.contDiffAt (hVe_open.mem_nhds hz0_Ve)
    have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ E₁)) V_e :=
      (hcomp_cd.fderiv_of_isOpen hVe_open (m := 0) (by simp)).continuousOn
    let U_reg : Set Euc4 := {z ∈ V_e | Function.Bijective (fderiv ℝ (e ∘ E₁) z)}
    have hUreg_open : IsOpen U_reg := isOpen_bijective_clm_on hVe_open hfd_cont
    have hz0_reg : z0 x ∈ U_reg :=
      ⟨hz0_Ve, by show Function.Bijective (fderiv ℝ (e ∘ E₁) (z0 x)); rw [hE₁_fd.fderiv]; exact hbij⟩
    let L_eq : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (L_π.comp D_Φ₁).toLinearMap hbij).toContinuousLinearEquiv
    have hfd_L : HasFDerivAt (e ∘ E₁) (L_eq : Euc4 →L[ℝ] Euc4) (z0 x) := by
      have hEq : (L_eq : Euc4 →L[ℝ] Euc4) = L_π.comp D_Φ₁ := ContinuousLinearMap.ext fun _ => rfl
      rw [hEq]; exact hE₁_fd
    let ph := hcomp_at.toOpenPartialHomeomorph (e ∘ E₁) hfd_L (by simp)
    have hgood_open : IsOpen (U_reg ∩ ph.source) := hUreg_open.inter ph.open_source
    have hz0_good : z0 x ∈ U_reg ∩ ph.source :=
      ⟨hz0_reg, hcomp_at.mem_toOpenPartialHomeomorph_source hfd_L (by simp)⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hgood_open (z0 x) hz0_good
    refine ⟨e, ρ, he, hρ_pos, fun z hz => (hρ_sub hz).1.1.1,
      fun z hz => ⟨(hρ_sub hz).1.1.2, (hρ_sub hz).1.2⟩, fun z₁ hz₁ z₂ hz₂ hEq => ?_⟩
    exact ph.injOn (hρ_sub hz₁).2 (hρ_sub hz₂).2 (congrArg e hEq)
  choose e_x ρ_x he_x hρx_pos hρx_Ω hρx_bij hρx_inj using hE₁_loc
  -- Clean choose without dependent proof:
  have hE₁_loc' : ∀ x : Euc 2, ∃ ρ : ℝ, 0 < ρ ∧
      (x ∈ Metric.closedBall (0 : Euc 2) 1 →
        ∃ e : OpenPartialHomeomorph M Euc4,
          e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
          Metric.ball (z0 x) ρ ⊆ Ω₁ ∧
          (∀ z ∈ Metric.ball (z0 x) ρ, E₁ z ∈ e.source ∧ Function.Bijective (fderiv ℝ (e ∘ E₁) z)) ∧
          Set.InjOn E₁ (Metric.ball (z0 x) ρ)) := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : Euc 2) 1
    · exact ⟨ρ_x x hx, hρx_pos x hx, fun _ => ⟨e_x x hx, he_x x hx, hρx_Ω x hx, hρx_bij x hx, hρx_inj x hx⟩⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
  choose r_loc hr_loc_pos hr_loc_spec using hE₁_loc'
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : Euc 2) 1).elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos (hr_loc_pos x))⟩)
  have hs_ne : s.Nonempty := by
    rcases mem_iUnion₂.mp (hs_cov (Metric.mem_closedBall_self zero_le_one)) with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  let sFin := hs_fin.toFinset
  have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨x, hx⟩; exact ⟨x, hs_fin.mem_toFinset.mpr hx⟩
  let r_min : ℝ := sFin.inf' hsFin_ne r_loc
  have hrmin_pos : 0 < r_min := (Finset.lt_inf'_iff hsFin_ne).mpr fun x _ => hr_loc_pos x
  -- Step 3: Pick `δ > 0` small enough for (a) `T.W`, (b) `Ω` + `HasControlDiameter`, (c) immersion on `StandardHandle`,
  -- AND (d) global injectivity on `attachingRegion` when `Set.InjOn f (sphere 0 1)`!
  obtain ⟨ε_ctrl, hε_ctrl_pos, hε_ctrl⟩ :=
    exists_c0_margin_preserve_hasControlDiameter_on hr (isCompact_closedBall (0 : Euc 2) 1)
      (hf.continuousOn.mono hD2) hf_small
  -- Open neighborhood `Ω_margin ⊆ Ω` around `f '' closedBall 0 1`!
  have hΩ_dist : ∃ ε_Ω : ℝ, 0 < ε_Ω ∧ ∀ x ∈ Metric.closedBall (0 : Euc 2) 1,
      Metric.ball (f x) ε_Ω ⊆ Ω := by
    have hpt : ∀ y : M, ∃ r : ℝ, 0 < r ∧ (y ∈ f '' Metric.closedBall 0 1 → Metric.ball y (2 * r) ⊆ Ω) := by
      intro y
      by_cases hy : y ∈ f '' Metric.closedBall (0 : Euc 2) 1
      · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ y (hfΩ hy)
        exact ⟨r / 2, half_pos hr_pos, fun _ => by simpa [mul_div_cancel₀] using hr_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
    choose rad hrad_pos hrad_sub using hpt
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun y hy => mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hrad_pos y)⟩)
    have ht_ne : t.Nonempty := by
      rcases mem_iUnion₂.mp (ht_cov ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩) with ⟨y, hy, _⟩
      exact ⟨y, hy⟩
    let tFin := ht_fin.toFinset
    have htFin_ne : tFin.Nonempty := by rcases ht_ne with ⟨y, hy⟩; exact ⟨y, ht_fin.mem_toFinset.mpr hy⟩
    let ε := tFin.inf' htFin_ne rad
    refine ⟨ε, (Finset.lt_inf'_iff htFin_ne).mpr fun y _ => hrad_pos y, fun x hx w hw => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov ⟨x, hx, rfl⟩) with ⟨c, hct, hxc⟩
    have hεc : ε ≤ rad c := Finset.inf'_le rad (ht_fin.mem_toFinset.mpr hct)
    apply hrad_sub c (ht_sub hct)
    rw [Metric.mem_ball] at hw hxc ⊢
    calc dist w c ≤ dist w (f x) + dist (f x) c := dist_triangle _ _ _
      _ < ε + rad c := add_lt_add hw hxc
      _ ≤ 2 * rad c := by linarith
  obtain ⟨ε_Ω, hεΩ_pos, hεΩ_sub⟩ := hΩ_dist
  -- Also if `Set.InjOn f (sphere 0 1)`, get lower separation `ε_sep > 0` for points at distance `≥ r_min / 4` on `S¹`!
  have hsep : ∃ ε_sep : ℝ, 0 < ε_sep ∧
      (Set.InjOn f (Metric.sphere (0 : Euc 2) 1) →
        ∀ x ∈ Metric.sphere (0 : Euc 2) 1, ∀ y ∈ Metric.sphere (0 : Euc 2) 1,
          r_min / 4 ≤ dist x y → ε_sep ≤ dist (f x) (f y)) := by
    by_cases hinjS : Set.InjOn f (Metric.sphere (0 : Euc 2) 1)
    · let P_far : Set (Euc 2 × Euc 2) :=
        {p ∈ Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1 | r_min / 4 ≤ dist p.1 p.2}
      have hP_cl : IsClosed P_far :=
        ((isCompact_sphere (0 : Euc 2) 1).isClosed.prod (isCompact_sphere (0 : Euc 2) 1).isClosed).inter
          (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
      have hP_cpt : IsCompact P_far :=
        ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_sphere (0 : Euc 2) 1)).of_isClosed_subset
          hP_cl (fun _ hp => hp.1)
      by_cases hPne : P_far.Nonempty
      · have hd_cont : ContinuousOn (fun p : Euc 2 × Euc 2 => dist (f p.1) (f p.2)) P_far := by
          have hf_S : ContinuousOn f (Metric.sphere (0 : Euc 2) 1) :=
            hf.continuousOn.mono (Metric.sphere_subset_closedBall.trans hD2)
          have h1 : ContinuousOn (fun p : Euc 2 × Euc 2 => f p.1) P_far :=
            hf_S.comp continuousOn_fst (fun _ hp => hp.1.1)
          have h2 : ContinuousOn (fun p : Euc 2 × Euc 2 => f p.2) P_far :=
            hf_S.comp continuousOn_snd (fun _ hp => hp.1.2)
          exact continuous_dist.comp_continuousOn (h1.prodMk h2)
        obtain ⟨p₀, hp₀, hp₀_min⟩ := hP_cpt.exists_isMinOn hPne hd_cont
        have hpos : 0 < dist (f p₀.1) (f p₀.2) := by
          rw [dist_pos]
          intro hEq
          have hxy : p₀.1 = p₀.2 := hinjS hp₀.1.1 hp₀.1.2 hEq
          have hd0 : dist p₀.1 p₀.2 = 0 := by rw [hxy, dist_self]
          linarith [hp₀.2]
        refine ⟨dist (f p₀.1) (f p₀.2), hpos, fun _ x hx y hy hfar => ?_⟩
        exact hp₀_min (show (x, y) ∈ P_far from ⟨⟨hx, hy⟩, hfar⟩)
      · rw [Set.not_nonempty_iff_eq_empty] at hPne
        exact ⟨1, zero_lt_one, fun _ x hx y hy hfar => False.elim (by
          have : (x, y) ∈ P_far := ⟨⟨hx, hy⟩, hfar⟩
          rw [hPne] at this; exact this)⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hinjS h)⟩
  obtain ⟨ε_sep, hεsep_pos, hεsep_bound⟩ := hsep
  let ε_all : ℝ := min (min ε_ctrl ε_Ω) (ε_sep / 3)
  have hεall_pos : 0 < ε_all := lt_min (lt_min hε_ctrl_pos hεΩ_pos) (by positivity)
  -- Uniform continuity of `E_of s (handleToEuc4 p)` in `s` as `s → 0`:
  -- Wait: even simpler! `E₁` is continuous on `Ω₁` and `E₁ (z0 x) = f x`!
  -- By compactness of `closedBall 0 1`, there exists `δ_c0 > 0` such that for all `x ∈ closedBall 0 1`
  -- and `‖y‖ < δ_c0`, `prodEucEquiv (x, y) ∈ Ω₁` and `dist (E₁ (prodEucEquiv (x, y))) (f x) < ε_all`!
  have hc0 : ∃ δ_c0 : ℝ, 0 < δ_c0 ∧ ∀ x ∈ Metric.closedBall (0 : Euc 2) 1,
      ∀ y : Euc 2, ‖y‖ < δ_c0 →
        prodEucEquiv (rfl : 2 + 2 = 4) (x, y) ∈ Ω₁ ∧
        dist (E₁ (prodEucEquiv (rfl : 2 + 2 = 4) (x, y))) (f x) < ε_all := by
    have hpt : ∀ x : Euc 2, ∃ η : ℝ, 0 < η ∧
        (x ∈ Metric.closedBall (0 : Euc 2) 1 →
          ∀ u ∈ Metric.ball x (2 * η), ∀ y : Euc 2, ‖y‖ < 2 * η →
            prodEucEquiv (rfl : 2 + 2 = 4) (u, y) ∈ Ω₁ ∧
            dist (E₁ (prodEucEquiv (rfl : 2 + 2 = 4) (u, y))) (f x) < ε_all / 2) := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : Euc 2) 1
      · have hcont := hE₁_sm.continuousOn.continuousAt (hΩ₁_open.mem_nhds (hz0_mem x hx))
        have hopen_xy : IsOpen {z ∈ Ω₁ | dist (E₁ z) (f x) < ε_all / 2} :=
          hE₁_sm.continuousOn.isOpen_inter_preimage hΩ₁_open
            (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
        have hmem0 : z0 x ∈ {z ∈ Ω₁ | dist (E₁ z) (f x) < ε_all / 2} :=
          ⟨hz0_mem x hx, by rw [hE₁_z0 x hx, dist_self]; positivity⟩
        obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen_xy (z0 x) hmem0
        refine ⟨ρ / 4, by positivity, fun _ u hu y hy => ?_⟩
        have hz_in : prodEucEquiv (rfl : 2 + 2 = 4) (u, y) ∈ Metric.ball (z0 x) ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : prodEucEquiv (rfl : 2 + 2 = 4) (u, y) - z0 x =
              prodEucEquiv (rfl : 2 + 2 = 4) (u - x, y) := by
            change prodEucEquiv (rfl : 2 + 2 = 4) (u, y) - prodEucEquiv (rfl : 2 + 2 = 4) (x, 0) = _
            rw [← map_sub]; congr 1; simp
          rw [hsub]
          have hnorm : ‖prodEucEquiv (rfl : 2 + 2 = 4) (u - x, y)‖ ≤ ‖u - x‖ + ‖y‖ := by
            have hsq : ‖prodEucEquiv (rfl : 2 + 2 = 4) (u - x, y)‖ ^ 2 = ‖u - x‖ ^ 2 + ‖y‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
              simp only [Real.norm_eq_abs, sq_abs]
              change (u 0 - x 0) ^ 2 + (u 1 - x 1) ^ 2 + y 0 ^ 2 + y 1 ^ 2 =
                ((u 0 - x 0) ^ 2 + (u 1 - x 1) ^ 2) + (y 0 ^ 2 + y 1 ^ 2)
              ring
            nlinarith [norm_nonneg (prodEucEquiv (rfl : 2 + 2 = 4) (u - x, y)),
              norm_nonneg (u - x), norm_nonneg y]
          have hu' : ‖u - x‖ < 2 * (ρ / 4) := by simpa [Metric.mem_ball, dist_eq_norm] using hu
          linarith
        exact hρ_sub hz_in
      · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
    choose η hη_pos hη_spec using hpt
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_closedBall (0 : Euc 2) 1).elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hη_pos x)⟩)
    have ht_ne : t.Nonempty := by
      rcases mem_iUnion₂.mp (ht_cov (Metric.mem_closedBall_self zero_le_one)) with ⟨x, hx, _⟩
      exact ⟨x, hx⟩
    let tFin := ht_fin.toFinset
    have htFin_ne : tFin.Nonempty := by rcases ht_ne with ⟨x, hx⟩; exact ⟨x, ht_fin.mem_toFinset.mpr hx⟩
    let δ₀ := tFin.inf' htFin_ne η
    refine ⟨δ₀, (Finset.lt_inf'_iff htFin_ne).mpr fun x _ => hη_pos x, fun x hx y hy => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hx) with ⟨c, hct, hxc⟩
    have hδc : δ₀ ≤ η c := Finset.inf'_le η (ht_fin.mem_toFinset.mpr hct)
    have hx2 : x ∈ Metric.ball c (2 * η c) := Metric.ball_subset_ball (by linarith [hη_pos c]) hxc
    have h1 := hη_spec c (ht_sub hct) x hx2 y (by linarith [hη_pos c])
    have h0 := hη_spec c (ht_sub hct) x hx2 0 (by rw [norm_zero]; linarith [hη_pos c])
    have h0' : dist (f x) (f c) < ε_all / 2 := by
      have hEq := hE₁_z0 x hx
      simpa [z0, hEq] using h0.2
    refine ⟨h1.1, ?_⟩
    calc dist (E₁ (prodEucEquiv (rfl : 2 + 2 = 4) (x, y))) (f x)
        ≤ dist (E₁ (prodEucEquiv (rfl : 2 + 2 = 4) (x, y))) (f c) + dist (f c) (f x) := dist_triangle _ _ _
      _ = dist (E₁ (prodEucEquiv (rfl : 2 + 2 = 4) (x, y))) (f c) + dist (f x) (f c) := by rw [dist_comm (f c)]
      _ < ε_all / 2 + ε_all / 2 := add_lt_add h1.2 h0'
      _ = ε_all := add_halves _
  obtain ⟨δ_c0, hδc0_pos, hδc0_spec⟩ := hc0
  -- Choose final scaling parameter `δ > 0`!
  let δ : ℝ := min (min (ρ_W / 8) (r_min / 8)) (min (δ_c0 / 2) (1 / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  have hδ_ρW : |δ| < ρ_W / 4 := by
    rw [abs_of_pos hδ_pos]
    have h1 : δ ≤ ρ_W / 8 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  let E : Euc4 → M := E_of δ
  -- Key identity: on `Metric.ball 0 R₁ × Metric.ball 0 (3/2)` (in particular around EVERY `handleToEuc4 p`!),
  -- `E z = E₁ (scale_δ z)` where `scale_δ (x, y) = (x, δ • y)`!
  let scale_δ : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.equivOfInverse
      ((prodEucEquiv (rfl : 2 + 2 = 4)).toContinuousLinearMap.comp
        (pL.prod (δ • pR)))
      ((prodEucEquiv (rfl : 2 + 2 = 4)).toContinuousLinearMap.comp
        (pL.prod (δ⁻¹ • pR)))
      (fun z => by
        ext i; fin_cases i
        · rfl
        · rfl
        · change δ⁻¹ * (δ * z 2) = z 2; field_simp [hδ_pos.ne']
        · change δ⁻¹ * (δ * z 3) = z 3; field_simp [hδ_pos.ne'])
      (fun z => by
        ext i; fin_cases i
        · rfl
        · rfl
        · change δ * (δ⁻¹ * z 2) = z 2; field_simp [hδ_pos.ne']
        · change δ * (δ⁻¹ * z 3) = z 3; field_simp [hδ_pos.ne'])
  have hscale_pL : ∀ z : Euc4, pL (scale_δ z) = pL z := fun z => by
    ext i; fin_cases i <;> rfl
  have hscale_pR : ∀ z : Euc4, pR (scale_δ z) = δ • pR z := fun z => by
    ext i; fin_cases i <;> rfl
  have hE_eq_E₁_near : ∀ z : Euc4, ‖pL z‖ < R₁ → ‖pR z‖ < 3 / 2 → E z = E₁ (scale_δ z) := by
    intro z hzL hzR
    have hqL_eq : qL z = pL z :=
      radialBallSquash_eq_self hR₁_pos hR₁_ltR (mem_closedBall_zero_iff.mpr hzL.le)
    have hqR_eq : qR z = pR z :=
      radialBallSquash_eq_self (by norm_num) (by norm_num) (mem_closedBall_zero_iff.mpr hzR.le)
    change T.π (T.Φ (f (qL z)) + δ • ((qR z 0) • ν₀ (qL z) + (qR z 1) • ν₁ (qL z))) =
      T.π (T.Φ (f (pL (scale_δ z))) + (pR (scale_δ z) 0) • ν₀ (pL (scale_δ z)) +
        (pR (scale_δ z) 1) • ν₁ (pL (scale_δ z)))
    rw [hqL_eq, hqR_eq, hscale_pL, hscale_pR]
    congr 1
    simp only [PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul, add_assoc]
  have hE_handle_dist : ∀ p : StandardHandle, dist (E (handleToEuc4 p)) (f p.1.1) < ε_all := by
    intro p
    have hp1 : ‖pL (handleToEuc4 p)‖ < R₁ := by
      rw [projLeft_handleToEuc4]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) hR₁_gt1
    have hp2 : ‖pR (handleToEuc4 p)‖ < 3 / 2 := by
      rw [projRight_handleToEuc4]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num)
    rw [hE_eq_E₁_near (handleToEuc4 p) hp1 hp2]
    have hsc_eq : scale_δ (handleToEuc4 p) = prodEucEquiv (rfl : 2 + 2 = 4) (p.1.1, δ • p.2.1) := by
      ext i; fin_cases i <;> rfl
    rw [hsc_eq]
    have hδy : ‖δ • p.2.1‖ < δ_c0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have h1 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      have h2 : δ ≤ δ_c0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith [norm_nonneg p.2.1]
    exact (hδc0_spec p.1.1 p.1.2 (δ • p.2.1) hδy).2
  refine ⟨E, hE_of_sm δ hδ_ρW, ?_, ?_, ?_, ?_, ?_⟩
  · -- Core agreement: `E (handleToEuc4 (x, 0)) = f x.1`
    intro x
    let p : StandardHandle := (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    have hp1 : ‖pL (handleToEuc4 p)‖ < R₁ := by
      rw [projLeft_handleToEuc4]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp x.2) hR₁_gt1
    have hp2 : ‖pR (handleToEuc4 p)‖ < 3 / 2 := by
      rw [projRight_handleToEuc4]; change ‖(0 : Euc 2)‖ < 3 / 2; rw [norm_zero]; norm_num
    rw [hE_eq_E₁_near (handleToEuc4 p) hp1 hp2]
    have hsc : scale_δ (handleToEuc4 p) = z0 x.1 := by
      change prodEucEquiv (rfl : 2 + 2 = 4) (pL (handleToEuc4 p), δ • pR (handleToEuc4 p)) =
        prodEucEquiv (rfl : 2 + 2 = 4) (x.1, 0)
      rw [projLeft_handleToEuc4, projRight_handleToEuc4]
      congr 1; simp [p]
    rw [hsc]
    exact hE₁_z0 x.1 x.2
  · -- `E '' (handleToEuc4 '' univ) ⊆ Ω`
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact hεΩ_sub p.1.1 p.1.2 (lt_of_lt_of_le (hE_handle_dist p) ((min_le_left _ _).trans (min_le_right _ _)))
  · -- `HasControlDiameter r δ_ctrl`
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ _ ⟨_, ⟨q, _, rfl⟩, rfl⟩
    -- Build a function `g_pq : Euc 2 → M` agreeing with `E(handleToEuc4 p)` at `p.1.1` and `E(handleToEuc4 q)` at `q.1.1`
    -- (or simply use `hε_ctrl` on a piecewise function `g` with `dist (g x) (f x) < ε_ctrl`!).
    let g_aux : Euc 2 → M := fun x =>
      if x = p.1.1 then E (handleToEuc4 p)
      else if x = q.1.1 then E (handleToEuc4 q)
      else f x
    have hg_close : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, dist (g_aux x) (f x) < ε_ctrl := by
      intro x _
      dsimp only [g_aux]
      split_ifs with h1 h2
      · subst h1; exact lt_of_lt_of_le (hE_handle_dist p) ((min_le_left _ _).trans (min_le_left _ _))
      · subst h2; exact lt_of_lt_of_le (hE_handle_dist q) ((min_le_left _ _).trans (min_le_left _ _))
      · rw [dist_self]; exact hε_ctrl_pos
    have hsmall_g := hε_ctrl g_aux hg_close
    by_cases hpq : p.1.1 = q.1.1
    · -- Both close to `f p.1.1`! Use two-step comparison or even better: apply `hε_ctrl` directly to TWO points?
      -- Wait: `g_aux` sets both to `E(p)` if `p.1.1 = q.1.1`! Instead, compare `E(p)` and `E(q)` using `r_p, r_q`?
      -- Even cleaner: `∀ x y ∈ closedBall 0 1, ∀ a b : M, dist a (f x) < ε_ctrl → dist b (f y) < ε_ctrl → dist (r a) (r b) < δ_ctrl (r a)`!
      -- Let's check: when `p.1.1 = q.1.1`, `p.1.1` has ONE value in `g_aux` — wait: can we use a nearby point? No, `g_aux` can fail if `p.1.1 = q.1.1`!
      -- Wait: we can prove the pairwise control-diameter lemma directly from `hε_ctrl`? NO: `hε_ctrl` only takes a single function `g : Euc 2 → M`!
      -- Let's check: for `x = p.1.1 = q.1.1`, pick ANY sequence `y_k → x` in `closedBall 0 1 \ {x}` (exists since `closedBall 0 1` has no isolated points!),
      -- set `g_k(x) = E(p)`, `g_k(y_k) = E(q)`, `g_k(z) = f z` otherwise! Wait — `dist (E q) (f y_k) < ε_ctrl` for large `k` since `dist (E q) (f x) < ε_ctrl` and `f y_k → f x`!!
      -- OMG!! THAT'S SO CLEVER!!
      have hlim_f : Tendsto (fun k : ℕ => f (if ‖p.1.1‖ = 0 then (1 / ((k : ℝ) + 2)) • mn_e0 else (1 - 1 / ((k : ℝ) + 2)) • p.1.1))
          atTop (𝓝 (f p.1.1)) := by
        let seq : ℕ → Euc 2 := fun k =>
          if ‖p.1.1‖ = 0 then (1 / ((k : ℝ) + 2)) • mn_e0 else (1 - 1 / ((k : ℝ) + 2)) • p.1.1
        have hseq_tend : Tendsto seq atTop (𝓝 p.1.1) := by
          by_cases h0 : ‖p.1.1‖ = 0
          · have hp0 : p.1.1 = 0 := norm_eq_zero.mp h0
            have hseq_eq : seq = fun k : ℕ => (1 / ((k : ℝ) + 2)) • mn_e0 := by
              funext k; simp [seq, h0]
            rw [hseq_eq, hp0]
            have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using hinv.smul_const mn_e0
          · have hseq_eq : seq = fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) • p.1.1 := by
              funext k; simp [seq, h0]
            rw [hseq_eq]
            have hinv : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
              have h0' : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa using tendsto_const_nhds.sub h0'
            simpa using hinv.smul_const p.1.1
        exact (hf.continuousOn.continuousAt (hU.mem_nhds (hD2 p.1.2))).tendsto.comp hseq_tend
      have hEq_dist : dist (E (handleToEuc4 q)) (f p.1.1) < ε_ctrl := by
        rw [hpq]; exact lt_of_lt_of_le (hE_handle_dist q) ((min_le_left _ _).trans (min_le_left _ _))
      have hev := hlim_f.eventually (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_comm]; exact hEq_dist : f p.1.1 ∈ Metric.ball (E (handleToEuc4 q)) ε_ctrl))
      obtain ⟨k, hk⟩ := hev.exists
      let yk : Euc 2 := if ‖p.1.1‖ = 0 then (1 / ((k : ℝ) + 2)) • mn_e0 else (1 - 1 / ((k : ℝ) + 2)) • p.1.1
      have hyk_cb : yk ∈ Metric.closedBall (0 : Euc 2) 1 := by
        rw [mem_closedBall_zero_iff]
        dsimp only [yk]
        split_ifs with h0
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))]
          have he0n : ‖mn_e0‖ = 1 := by simp [mn_e0, PiLp.norm_single]
          rw [he0n, mul_one]
          exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
        · rw [norm_smul, Real.norm_eq_abs]
          have hpos : 0 < 1 - 1 / ((k : ℝ) + 2) := by
            have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
            linarith
          have hle1 : 1 - 1 / ((k : ℝ) + 2) ≤ 1 := by
            have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
            linarith
          rw [abs_of_pos hpos]
          have hp1 : ‖p.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
          nlinarith [norm_nonneg p.1.1]
      have hyk_ne : yk ≠ p.1.1 := by
        dsimp only [yk]
        split_ifs with h0
        · intro hEq
          have hn := congrArg norm hEq
          rw [h0, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2))] at hn
          have he0n : ‖mn_e0‖ = 1 := by simp [mn_e0, PiLp.norm_single]
          rw [he0n, mul_one] at hn
          exact (div_pos zero_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)).ne' hn
        · intro hEq
          have hn := congrArg norm hEq
          have hpos : 0 < 1 - 1 / ((k : ℝ) + 2) := by
            have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
            linarith
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hn
          have hpn : 0 < ‖p.1.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          have hfrac : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          nlinarith
      let g2 : Euc 2 → M := fun x =>
        if x = p.1.1 then E (handleToEuc4 p)
        else if x = yk then E (handleToEuc4 q)
        else f x
      have hg2_close : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, dist (g2 x) (f x) < ε_ctrl := by
        intro x _
        dsimp only [g2]
        split_ifs with h1 h2
        · subst h1; exact lt_of_lt_of_le (hE_handle_dist p) ((min_le_left _ _).trans (min_le_left _ _))
        · subst h2; rw [dist_comm]; exact hk
        · rw [dist_self]; exact hε_ctrl_pos
      have hs2 := hε_ctrl g2 hg2_close
      have hp_mem : E (handleToEuc4 p) ∈ g2 '' Metric.closedBall (0 : Euc 2) 1 :=
        ⟨p.1.1, p.1.2, by simp [g2]⟩
      have hq_mem : E (handleToEuc4 q) ∈ g2 '' Metric.closedBall (0 : Euc 2) 1 :=
        ⟨yk, hyk_cb, by simp [g2, hyk_ne]⟩
      exact hs2 _ hp_mem _ hq_mem
    · have hp_mem : E (handleToEuc4 p) ∈ g_aux '' Metric.closedBall (0 : Euc 2) 1 :=
        ⟨p.1.1, p.1.2, by simp [g_aux]⟩
      have hq_mem : E (handleToEuc4 q) ∈ g_aux '' Metric.closedBall (0 : Euc 2) 1 :=
        ⟨q.1.1, q.1.2, by simp [g_aux, Ne.symm hpq]⟩
      exact hsmall_g _ hp_mem _ hq_mem
  · -- Immersion at every `p : StandardHandle`!
    intro p
    rcases mem_iUnion₂.mp (hs_cov p.1.2) with ⟨c, hcs, hpc⟩
    obtain ⟨e, he_max, hball_Ω, hball_bij, _⟩ := hr_loc_spec c (hs_sub hcs)
    have hrmin_le : r_min ≤ r_loc c := Finset.inf'_le r_loc (hs_fin.mem_toFinset.mpr hcs)
    have hsc_in : scale_δ (handleToEuc4 p) ∈ Metric.ball (z0 c) (r_loc c) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : scale_δ (handleToEuc4 p) - z0 c =
          prodEucEquiv (rfl : 2 + 2 = 4) (p.1.1 - c, δ • p.2.1) := by
        change prodEucEquiv (rfl : 2 + 2 = 4) (pL (handleToEuc4 p), δ • pR (handleToEuc4 p)) -
            prodEucEquiv (rfl : 2 + 2 = 4) (c, 0) = _
        rw [projLeft_handleToEuc4, projRight_handleToEuc4, ← map_sub]
        congr 1; simp
      rw [hsub]
      have hnorm : ‖prodEucEquiv (rfl : 2 + 2 = 4) (p.1.1 - c, δ • p.2.1)‖ ≤ ‖p.1.1 - c‖ + ‖δ • p.2.1‖ := by
        have hsq : ‖prodEucEquiv (rfl : 2 + 2 = 4) (p.1.1 - c, δ • p.2.1)‖ ^ 2 =
            ‖p.1.1 - c‖ ^ 2 + ‖δ • p.2.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          change (p.1.1 0 - c 0) ^ 2 + (p.1.1 1 - c 1) ^ 2 + (δ * p.2.1 0) ^ 2 + (δ * p.2.1 1) ^ 2 =
            ((p.1.1 0 - c 0) ^ 2 + (p.1.1 1 - c 1) ^ 2) + ((δ * p.2.1 0) ^ 2 + (δ * p.2.1 1) ^ 2)
          ring
        nlinarith [norm_nonneg (prodEucEquiv (rfl : 2 + 2 = 4) (p.1.1 - c, δ • p.2.1)),
          norm_nonneg (p.1.1 - c), norm_nonneg (δ • p.2.1)]
      have hpc' : ‖p.1.1 - c‖ < r_loc c / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hpc
      have hδy : ‖δ • p.2.1‖ ≤ r_min / 8 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        have h1 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        have h2 : δ ≤ r_min / 8 := (min_le_left _ _).trans (min_le_right _ _)
        nlinarith [norm_nonneg p.2.1]
      linarith [hr_loc_pos c]
    have hp1 : ‖pL (handleToEuc4 p)‖ < R₁ := by
      rw [projLeft_handleToEuc4]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) hR₁_gt1
    have hp2 : ‖pR (handleToEuc4 p)‖ < 3 / 2 := by
      rw [projRight_handleToEuc4]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num)
    have hE_eq_p : E (handleToEuc4 p) = E₁ (scale_δ (handleToEuc4 p)) :=
      hE_eq_E₁_near (handleToEuc4 p) hp1 hp2
    obtain ⟨hsrc, hbij⟩ := hball_bij (scale_δ (handleToEuc4 p)) hsc_in
    refine ⟨e, he_max, hE_eq_p.symm ▸ hsrc, ?_⟩
    -- Compute `fderiv (e ∘ E) (handleToEuc4 p) = (fderiv (e ∘ E₁) (scale_δ (handleToEuc4 p))).comp scale_δ`!
    have hev : (e ∘ E) =ᶠ[𝓝 (handleToEuc4 p)] (e ∘ E₁) ∘ scale_δ := by
      let U_p : Set Euc4 := {z | ‖pL z‖ < R₁ ∧ ‖pR z‖ < 3 / 2}
      have hUp_open : IsOpen U_p :=
        (isOpen_lt (continuous_norm.comp pL.continuous) continuous_const).inter
          (isOpen_lt (continuous_norm.comp pR.continuous) continuous_const)
      filter_upwards [hUp_open.mem_nhds ⟨hp1, hp2⟩] with z hz
      exact congrArg e (hE_eq_E₁_near z hz.1 hz.2)
    have hE1_diff : DifferentiableAt ℝ (e ∘ E₁) (scale_δ (handleToEuc4 p)) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ E₁) (scale_δ (handleToEuc4 p)) :=
        ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hsrc)).comp
          (scale_δ (handleToEuc4 p)) (hE₁_sm.contMDiffAt (hΩ₁_open.mem_nhds (hball_Ω hsc_in)))
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hfd_comp : HasFDerivAt ((e ∘ E₁) ∘ scale_δ)
        ((fderiv ℝ (e ∘ E₁) (scale_δ (handleToEuc4 p))).comp scale_δ.toContinuousLinearMap)
        (handleToEuc4 p) :=
      hE1_diff.hasFDerivAt.comp (handleToEuc4 p) scale_δ.hasFDerivAt
    have hfd_eq : fderiv ℝ (e ∘ E) (handleToEuc4 p) =
        (fderiv ℝ (e ∘ E₁) (scale_δ (handleToEuc4 p))).comp scale_δ.toContinuousLinearMap :=
      (hfd_comp.congr_of_eventuallyEq hev).fderiv
    rw [hfd_eq]
    exact hbij.comp scale_δ.bijective
  · -- Injectivity on `handleToEuc4 '' attachingRegion` when `Set.InjOn f (sphere 0 1)`!
    intro hinjS
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hEq
    by_cases hfar : r_min / 4 ≤ dist p.1.1 q.1.1
    · exfalso
      have hsep_le := hεsep_bound hinjS p.1.1 hp q.1.1 hq hfar
      have h1 : dist (E (handleToEuc4 p)) (f p.1.1) < ε_sep / 3 :=
        lt_of_lt_of_le (hE_handle_dist p) (min_le_right _ _)
      have h2 : dist (E (handleToEuc4 q)) (f q.1.1) < ε_sep / 3 :=
        lt_of_lt_of_le (hE_handle_dist q) (min_le_right _ _)
      have htri : dist (f p.1.1) (f q.1.1) ≤
          dist (f p.1.1) (E (handleToEuc4 p)) + dist (E (handleToEuc4 q)) (f q.1.1) := by
        rw [← hEq]; exact dist_triangle _ _ _
      rw [dist_comm (f p.1.1) (E (handleToEuc4 p))] at htri
      linarith
    · push Not at hfar
      rcases mem_iUnion₂.mp (hs_cov p.1.2) with ⟨c, hcs, hpc⟩
      obtain ⟨_, _, _, _, hball_inj⟩ := hr_loc_spec c (hs_sub hcs)
      have hrmin_le : r_min ≤ r_loc c := Finset.inf'_le r_loc (hs_fin.mem_toFinset.mpr hcs)
      have hsc_in_of : ∀ r_pt : StandardHandle, dist r_pt.1.1 c < 3 * r_loc c / 4 →
          scale_δ (handleToEuc4 r_pt) ∈ Metric.ball (z0 c) (r_loc c) := by
        intro r_pt hr_dist
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : scale_δ (handleToEuc4 r_pt) - z0 c =
            prodEucEquiv (rfl : 2 + 2 = 4) (r_pt.1.1 - c, δ • r_pt.2.1) := by
          change prodEucEquiv (rfl : 2 + 2 = 4) (pL (handleToEuc4 r_pt), δ • pR (handleToEuc4 r_pt)) -
              prodEucEquiv (rfl : 2 + 2 = 4) (c, 0) = _
          rw [projLeft_handleToEuc4, projRight_handleToEuc4, ← map_sub]
          congr 1; simp
        rw [hsub]
        have hnorm : ‖prodEucEquiv (rfl : 2 + 2 = 4) (r_pt.1.1 - c, δ • r_pt.2.1)‖ ≤
            ‖r_pt.1.1 - c‖ + ‖δ • r_pt.2.1‖ := by
          have hsq : ‖prodEucEquiv (rfl : 2 + 2 = 4) (r_pt.1.1 - c, δ • r_pt.2.1)‖ ^ 2 =
              ‖r_pt.1.1 - c‖ ^ 2 + ‖δ • r_pt.2.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
              Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [Real.norm_eq_abs, sq_abs]
            change (r_pt.1.1 0 - c 0) ^ 2 + (r_pt.1.1 1 - c 1) ^ 2 +
                (δ * r_pt.2.1 0) ^ 2 + (δ * r_pt.2.1 1) ^ 2 =
              ((r_pt.1.1 0 - c 0) ^ 2 + (r_pt.1.1 1 - c 1) ^ 2) +
                ((δ * r_pt.2.1 0) ^ 2 + (δ * r_pt.2.1 1) ^ 2)
            ring
          nlinarith [norm_nonneg (prodEucEquiv (rfl : 2 + 2 = 4) (r_pt.1.1 - c, δ • r_pt.2.1)),
            norm_nonneg (r_pt.1.1 - c), norm_nonneg (δ • r_pt.2.1)]
        have hδy : ‖δ • r_pt.2.1‖ ≤ r_min / 8 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
          have h1 : ‖r_pt.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp r_pt.2.2
          have h2 : δ ≤ r_min / 8 := (min_le_left _ _).trans (min_le_right _ _)
          nlinarith [norm_nonneg r_pt.2.1]
        have hr_norm : ‖r_pt.1.1 - c‖ < 3 * r_loc c / 4 := by rwa [← dist_eq_norm]
        linarith [hr_loc_pos c]
      have hp_dist : dist p.1.1 c < 3 * r_loc c / 4 := by
        have h1 : dist p.1.1 c < r_loc c / 2 := Metric.mem_ball.mp hpc
        linarith [hr_loc_pos c]
      have hq_dist : dist q.1.1 c < 3 * r_loc c / 4 := by
        have h1 : dist p.1.1 c < r_loc c / 2 := Metric.mem_ball.mp hpc
        calc dist q.1.1 c ≤ dist q.1.1 p.1.1 + dist p.1.1 c := dist_triangle _ _ _
          _ = dist p.1.1 q.1.1 + dist p.1.1 c := by rw [dist_comm q.1.1]
          _ < r_min / 4 + r_loc c / 2 := add_lt_add hfar h1
          _ ≤ 3 * r_loc c / 4 := by linarith
      have hp_in := hsc_in_of p hp_dist
      have hq_in := hsc_in_of q hq_dist
      have hp1 : ‖pL (handleToEuc4 p)‖ < R₁ := by
        rw [projLeft_handleToEuc4]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) hR₁_gt1
      have hp2 : ‖pR (handleToEuc4 p)‖ < 3 / 2 := by
        rw [projRight_handleToEuc4]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num)
      have hq1 : ‖pL (handleToEuc4 q)‖ < R₁ := by
        rw [projLeft_handleToEuc4]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp q.1.2) hR₁_gt1
      have hq2 : ‖pR (handleToEuc4 q)‖ < 3 / 2 := by
        rw [projRight_handleToEuc4]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp q.2.2) (by norm_num)
      rw [hE_eq_E₁_near (handleToEuc4 p) hp1 hp2, hE_eq_E₁_near (handleToEuc4 q) hq1 hq2] at hEq
      exact scale_δ.injective (hball_inj hp_in hq_in hEq)

/-- **Direct `CInfFramedDisc` Builder from ANY Smooth Immersed 2-Disc Embedded on `S¹`
(`exists_cinfFramedDisc_of_immersion_2_4`)**:
Given ANY smooth metrizable 4-manifold `M`, continuous `r : M → HalfLine`, `δ : ControlRadius`,
closed obstacle `K`, and ANY `C^∞` immersion `f : U ⊆ Euc 2 → M` (`closedBall 0 1 ⊆ U`) avoiding
`K`, injective on `SphereS1`, and satisfying `HasControlDiameter r δ (f '' closedBall 0 1)`,
unconditionally constructs a **`FramedDiskBoundary M K`** and a **GENUINE `CInfFramedDisc b`**
whose core is `f` (`∀ x : ClosedD2, D.core x = f x.1`) and whose entire framing satisfies
`HasControlDiameter r δ (Set.range D.framing)`! -/
theorem exists_cinfFramedDisc_of_immersion_2_4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_ctrl : ControlRadius}
    {K : Set M} (hK : IsClosed K)
    {f : Euc 2 → M} {U : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (himm : ∀ x ∈ U, IsManifoldImmersionAt 2 4 f x)
    (hD2 : Metric.closedBall (0 : Euc 2) 1 ⊆ U)
    (hf_disjK : Disjoint (f '' Metric.closedBall (0 : Euc 2) 1) K)
    (hf_small : HasControlDiameter r δ_ctrl (f '' Metric.closedBall (0 : Euc 2) 1))
    (hf_injS : Set.InjOn f (Metric.sphere (0 : Euc 2) 1)) :
    ∃ (b : FramedDiskBoundary M K) (D : CInfFramedDisc b),
      (∀ x : ClosedD2, D.core x = f x.1) ∧
      HasControlDiameter r δ_ctrl (Set.range D.framing) := by
  obtain ⟨E, hE_sm, hE_core, hE_K, hE_small, hE_imm, hE_inj⟩ :=
    exists_manifold_tubular_framing_of_immersion_2_4 hr hU hf himm hD2
      hK.isOpen_compl (Set.subset_compl_iff_disjoint_right.mpr hf_disjK) hf_small
  have hE_disjK : Disjoint (E '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K :=
    Set.subset_compl_iff_disjoint_right.mp hE_K
  have hAtt_cpt : CompactSpace attachingRegion := by
    refine isCompact_iff_compactSpace.mp ?_
    have hcl : IsClosed attachingRegion := by
      have : attachingRegion = (fun p : StandardHandle => (p.1 : Euc 2)) ⁻¹' Metric.sphere (0 : Euc 2) 1 := rfl
      rw [this]
      exact (isCompact_sphere (0 : Euc 2) 1).isClosed.preimage
        (continuous_subtype_val.comp continuous_fst)
    exact hcl.isCompact
  let bMap : attachingRegion → M := fun p => E (handleToEuc4 p.1)
  have hb_cont : Continuous bMap :=
    hE_sm.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
  have hb_inj : Function.Injective bMap := fun p q hEq => by
    have h1 := hE_inj hf_injS ⟨p.1, p.2, rfl⟩ ⟨q.1, q.2, rfl⟩ hEq
    exact Subtype.ext (isEmbedding_handleToEuc4.injective h1)
  let b : FramedDiskBoundary M K :=
    { map := bMap
      isEmbedding := (hb_cont.isClosedEmbedding hb_inj).isEmbedding
      disjoint_obstacle := by
        refine hE_disjK.mono_left ?_
        rintro _ ⟨p, rfl⟩
        exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩ }
  let D : CInfFramedDisc b :=
    cinfFramedDisc_of_bijective_normalExp_manifold b (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < 2 ^ 2) E hE_sm.contMDiffOn (fun _ => rfl) hE_disjK hE_imm
  refine ⟨b, D, fun x => hE_core x, ?_⟩
  have hrange : Set.range D.framing = E '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  rw [hrange]; exact hE_small

end ManifoldTubularFraming

/-! ## Part 3 — Unconditional Whitney 4D Generic Self-Transverse Surface Immersion on Smooth 4-Manifolds -/

section ManifoldGenericImmersion

open Classical in
/-- Chart-localized smooth perturbation of `f : Euc 2 → M` inside a chart `e` using a bump `χ`. -/
private def chartLocPert {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (e : OpenPartialHomeomorph M Euc4) (W : Set (Euc 2)) (f : Euc 2 → M)
    (χ : Euc 2 → ℝ) (P : Euc 2 → Euc4) (x : Euc 2) : M :=
  if x ∈ W then e.symm (e (f x) + χ x • P x) else f x

/-- Standard `ContDiffBump` on `Euc 2` equal to `1` on `closedBall c (5 * ρ / 4)` and `0` outside
`ball c (7 * ρ / 4)`. -/
private def discLocBump (c : Euc 2) {ρ : ℝ} (hρ : 0 < ρ) : ContDiffBump c where
  rIn := 5 * ρ / 4
  rOut := 7 * ρ / 4
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

/-- Compact-image target margin: if `f '' closedBall c (2 * ρ) ⊆ e.source`, there is `η > 0`
such that `e (f x) + w ∈ e.target` for all `x ∈ closedBall c (2 * ρ)` and `‖w‖ < η`. -/
private lemma exists_chart_target_margin {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    {e : OpenPartialHomeomorph M Euc4} {f : Euc 2 → M} {c : Euc 2} {ρ : ℝ}
    (hf_cont : ContinuousOn f (Metric.closedBall c (2 * ρ)))
    (hf_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Metric.closedBall c (2 * ρ), ∀ w : Euc4, ‖w‖ < η →
      e (f x) + w ∈ e.target := by
  let K_e : Set Euc4 := (e ∘ f) '' Metric.closedBall c (2 * ρ)
  have hKe_cpt : IsCompact K_e :=
    (isCompact_closedBall c (2 * ρ)).image_of_continuousOn
      (e.continuousOn.comp hf_cont (fun x hx => hf_src ⟨x, hx, rfl⟩))
  have hKe_sub : K_e ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hf_src ⟨x, hx, rfl⟩)
  by_cases hKne : K_e.Nonempty
  · have hpt : ∀ u : Euc4, ∃ r : ℝ, 0 < r ∧ (u ∈ K_e → Metric.ball u (2 * r) ⊆ e.target) := by
      intro u
      by_cases hu : u ∈ K_e
      · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target u (hKe_sub hu)
        exact ⟨r / 2, half_pos hr_pos, fun _ => by simpa [mul_div_cancel₀] using hr_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hu h)⟩
    choose rad hrad_pos hrad_sub using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hKe_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun u hu => mem_iUnion₂.mpr ⟨u, hu, Metric.mem_ball_self (hrad_pos u)⟩)
    have hs_ne : s.Nonempty := by
      rcases hKne with ⟨u, hu⟩
      rcases mem_iUnion₂.mp (hs_cov hu) with ⟨v, hv, _⟩
      exact ⟨v, hv⟩
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨v, hv⟩; exact ⟨v, hs_fin.mem_toFinset.mpr hv⟩
    let η := sFin.inf' hsFin_ne rad
    refine ⟨η, (Finset.lt_inf'_iff hsFin_ne).mpr fun v _ => hrad_pos v, fun x hx w hw => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨v, hvs, huv⟩
    have hηv : η ≤ rad v := Finset.inf'_le rad (hs_fin.mem_toFinset.mpr hvs)
    apply hrad_sub v (hs_sub hvs)
    rw [Metric.mem_ball] at huv ⊢
    calc dist (e (f x) + w) v ≤ dist (e (f x) + w) (e (f x)) + dist (e (f x)) v := dist_triangle _ _ _
      _ = ‖w‖ + dist (e (f x)) v := by rw [dist_eq_norm, add_sub_cancel_left]
      _ < η + rad v := add_lt_add hw huv
      _ ≤ 2 * rad v := by linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, zero_lt_one, fun x hx _ _ => False.elim ?_⟩
    have : e (f x) ∈ K_e := ⟨x, hx, rfl⟩
    rw [hKne] at this; exact this

/-- Smoothness and exact local formulas for `chartLocPert` using `discLocBump`. -/
private lemma chartLocPert_smooth {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set (Euc 2)} (hU : IsOpen U) {f : Euc 2 → M}
    (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P)
    (hP_tgt : ∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (discLocBump c hρ x) • P x ∈ e.target) :
    let g := chartLocPert e (Metric.ball c (2 * ρ)) f (discLocBump c hρ) P
    ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U ∧
    (∀ x ∉ Metric.closedBall c (7 * ρ / 4), g x = f x) ∧
    (∀ x ∈ Metric.ball c (2 * ρ), g x ∈ e.source ∧ e (g x) = e (f x) + (discLocBump c hρ x) • P x) ∧
    (∀ x ∈ Metric.closedBall c (5 * ρ / 4), g x ∈ e.source ∧ e (g x) = e (f x) + P x) := by
  intro g
  let b := discLocBump c hρ
  have hzero_out : ∀ x, x ∉ Metric.closedBall c (7 * ρ / 4) → b x = 0 := by
    intro x hx
    apply b.zero_of_le_dist
    change 7 * ρ / 4 ≤ dist x c
    by_contra hlt; push Not at hlt
    exact hx (Metric.mem_closedBall.mpr hlt.le)
  have hg_out : ∀ x ∉ Metric.closedBall c (7 * ρ / 4), g x = f x := by
    intro x hx
    dsimp only [g, chartLocPert]
    split_ifs with hW
    · rw [hzero_out x hx, zero_smul, add_zero]
      exact e.left_inv (hcb_src ⟨x, Metric.ball_subset_closedBall hW, rfl⟩)
    · rfl
  have hg_in : ∀ x ∈ Metric.ball c (2 * ρ), g x ∈ e.source ∧ e (g x) = e (f x) + b x • P x := by
    intro x hx
    have htgt := hP_tgt x (Metric.ball_subset_closedBall hx)
    dsimp only [g, chartLocPert]
    simp only [hx, ↓reduceIte]
    exact ⟨e.map_target htgt, e.right_inv htgt⟩
  have hg_core : ∀ x ∈ Metric.closedBall c (5 * ρ / 4), g x ∈ e.source ∧ e (g x) = e (f x) + P x := by
    intro x hx
    have hx2 : x ∈ Metric.ball c (2 * ρ) :=
      Metric.closedBall_subset_ball (by linarith) hx
    have hb1 : b x = 1 := b.one_of_mem_closedBall hx
    rcases hg_in x hx2 with ⟨h1, h2⟩
    rw [hb1, one_smul] at h2
    exact ⟨h1, h2⟩
  have hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U := by
    intro x hxU
    by_cases hx2 : x ∈ Metric.ball c (2 * ρ)
    · have h1 : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ f) (Metric.ball c (2 * ρ)) :=
        (contMDiffOn_of_mem_maximalAtlas he).comp
          (hf.mono (Metric.ball_subset_closedBall.trans hcb_U))
          (fun z hz => hcb_src ⟨z, Metric.ball_subset_closedBall hz, rfl⟩)
      have h1_cd : ContDiffOn ℝ ∞ (e ∘ f) (Metric.ball c (2 * ρ)) :=
        contMDiffOn_iff_contDiffOn.mp h1
      have hsum_cd : ContDiffOn ℝ ∞ (fun z => e (f z) + b z • P z) (Metric.ball c (2 * ρ)) :=
        h1_cd.add ((b.contDiff.contDiffOn).smul hP_sm.contDiffOn)
      have hcomp_md : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun z => e.symm (e (f z) + b z • P z)) (Metric.ball c (2 * ρ)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he).comp hsum_cd.contMDiffOn
          (fun z hz => hP_tgt z (Metric.ball_subset_closedBall hz))
      have hev : g =ᶠ[𝓝 x] fun z => e.symm (e (f z) + b z • P z) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx2] with z hz
        dsimp only [g, b, chartLocPert]; simp only [hz, ↓reduceIte]
      exact ((hcomp_md.contMDiffAt (Metric.isOpen_ball.mem_nhds hx2)).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hx_out : x ∉ Metric.closedBall c (7 * ρ / 4) := fun h =>
        hx2 (Metric.closedBall_subset_ball (by linarith) h)
      have hopen_out : IsOpen (Metric.closedBall c (7 * ρ / 4))ᶜ := isClosed_closedBall.isOpen_compl
      have hev : g =ᶠ[𝓝 x] f := by
        filter_upwards [hopen_out.mem_nhds hx_out] with z hz
        exact hg_out z hz
      exact ((hf.contMDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq hev).contMDiffWithinAt
  exact ⟨hg_sm, hg_out, hg_in, hg_core⟩

/-- Named parameterized local chart perturbation (prevents `isDefEq` unfolding in `C^1` lemmas). -/
private def chartLocPertParam {E_par : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (e : OpenPartialHomeomorph M Euc4) (c : Euc 2) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Euc 2 → M) (P : E_par × Euc 2 → Euc4) (p : E_par) (x : Euc 2) : M :=
  chartLocPert e (Metric.ball c (2 * ρ)) f (discLocBump c hρ) (fun z => P (p, z)) x

/-- **Joint `C^1` Continuity of Parameterized Local Chart Perturbations**:
For ANY normed parameter space `E_par` and ANY `C^∞` family `P : E_par × Euc 2 → Euc4` with
`∀ x, P (0, x) = 0`, at EVERY point `a ∈ U` and EVERY maximal-atlas chart `e_a` at `f a`,
there exist `η_a > 0, r_a > 0` such that `(p, z) ↦ e_a (g p z)` is jointly `C^∞` on
`ball 0 η_a × ball a r_a`, AND `(p, z) ↦ fderiv ℝ (e_a ∘ g p) z` is jointly continuous! -/
private lemma chartLocPert_joint_c1 {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set (Euc 2)} (hU : IsOpen U) {f : Euc 2 → M}
    (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0)
    {a : Euc 2} (haU : a ∈ U)
    {e_a : OpenPartialHomeomorph M Euc4} (hea : e_a ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hfa_src : f a ∈ e_a.source) :
    ∃ (η_a r_a : ℝ), 0 < η_a ∧ 0 < r_a ∧ Metric.ball a r_a ⊆ U ∧
      (∀ p ∈ Metric.ball (0 : E_par) η_a, ∀ z ∈ Metric.ball a r_a,
        chartLocPertParam e c hρ f P p z ∈ e_a.source) ∧
      ContinuousOn (fun q : E_par × Euc 2 => chartLocPertParam e c hρ f P q.1 q.2)
        (Metric.ball (0 : E_par) η_a ×ˢ Metric.ball a r_a) ∧
      ContDiffOn ℝ ∞ (fun q : E_par × Euc 2 => e_a (chartLocPertParam e c hρ f P q.1 q.2))
        (Metric.ball (0 : E_par) η_a ×ˢ Metric.ball a r_a) ∧
      ContinuousOn (fun q : E_par × Euc 2 => fderiv ℝ (e_a ∘ chartLocPertParam e c hρ f P q.1) q.2)
        (Metric.ball (0 : E_par) η_a ×ˢ Metric.ball a r_a) := by
  let g : E_par → Euc 2 → M := chartLocPertParam e c hρ f P
  let b := discLocBump c hρ
  by_cases ha2 : a ∈ Metric.ball c (2 * ρ)
  · -- Case 1: `a ∈ ball c (2 * ρ)` — `g p z = e.symm (e (f z) + b z • P (p, z))`!
    let H : E_par × Euc 2 → Euc4 := fun q => e (f q.2) + b q.2 • P q
    have hef_cd : ContDiffOn ℝ ∞ (e ∘ f) (Metric.ball c (2 * ρ)) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he).comp
          (hf.mono (Metric.ball_subset_closedBall.trans hcb_U))
          (fun z hz => hcb_src ⟨z, Metric.ball_subset_closedBall hz, rfl⟩))
    have hH_cd : ContDiffOn ℝ ∞ H (Set.univ ×ˢ Metric.ball c (2 * ρ)) :=
      (hef_cd.comp contDiffOn_snd (fun _ hq => (by exact hq.2))).add
        ((b.contDiff.contDiffOn.comp contDiffOn_snd (fun _ _ => mem_univ _)).smul hP_sm.contDiffOn)
    let V_e : Set Euc4 := e.target ∩ e.symm ⁻¹' e_a.source
    have hVe_open : IsOpen V_e := e.continuousOn_symm.isOpen_inter_preimage e.open_target e_a.open_source
    have hH0_Ve : H (0, a) ∈ V_e := by
      have h0 : H (0, a) = e (f a) := by dsimp only [H]; rw [hP0 a, smul_zero, add_zero]
      rw [h0]
      have hfa_e : f a ∈ e.source := hcb_src ⟨a, Metric.ball_subset_closedBall ha2, rfl⟩
      exact ⟨e.map_source hfa_e, by rw [Set.mem_preimage, e.left_inv hfa_e]; exact hfa_src⟩
    let Ω_q : Set (E_par × Euc 2) := (Set.univ ×ˢ Metric.ball c (2 * ρ)) ∩ H ⁻¹' V_e
    have hΩq_open : IsOpen Ω_q :=
      hH_cd.continuousOn.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball) hVe_open
    have h0a_Ωq : (0, a) ∈ Ω_q := ⟨⟨mem_univ _, ha2⟩, hH0_Ve⟩
    obtain ⟨ρ_q, hρq_pos, hρq_sub⟩ := Metric.isOpen_iff.mp hΩq_open (0, a) h0a_Ωq
    have hbox_sub : Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q ⊆ Ω_q := by
      rintro ⟨p, z⟩ ⟨hp, hz⟩
      apply hρq_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hp) (Metric.mem_ball.mp hz)
    have htr_cd : ContDiffOn ℝ ∞ (e_a ∘ e.symm) V_e :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas hea).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas he).mono Set.inter_subset_left) Set.inter_subset_right)
    let F : E_par × Euc 2 → Euc4 := (e_a ∘ e.symm) ∘ H
    have hF_cd : ContDiffOn ℝ ∞ F (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
      htr_cd.comp (hH_cd.mono (hbox_sub.trans Set.inter_subset_left)) (hbox_sub.trans Set.inter_subset_right)
    have hbox_open : IsOpen (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hg_eq_esymm : ∀ q ∈ Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q, g q.1 q.2 = e.symm (H q) := by
      rintro ⟨p, z⟩ hq
      have hq2 : z ∈ Metric.ball c (2 * ρ) := (hbox_sub hq).1.2
      dsimp only [g, b, chartLocPertParam, chartLocPert, H]; simp only [hq2, ↓reduceIte]
    have hF_eq : ∀ q ∈ Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q, e_a (g q.1 q.2) = F q := fun q hq => by
      rw [hg_eq_esymm q hq]; rfl
    have hball_sub_U : Metric.ball a ρ_q ⊆ U := by
      intro z hz
      have h0z : ((0 : E_par), z) ∈ Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q :=
        ⟨Metric.mem_ball_self hρq_pos, hz⟩
      exact hcb_U (Metric.ball_subset_closedBall (hbox_sub h0z).1.2)
    have hsrc_ok : ∀ p ∈ Metric.ball (0 : E_par) ρ_q, ∀ z ∈ Metric.ball a ρ_q, g p z ∈ e_a.source := by
      intro p hp z hz
      have hpz : (p, z) ∈ Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q := ⟨hp, hz⟩
      have hmem : H (p, z) ∈ V_e := (hbox_sub hpz).2
      rw [hg_eq_esymm (p, z) hpz]
      exact hmem.2
    have hcont_g : ContinuousOn (fun q : E_par × Euc 2 => g q.1 q.2)
        (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) := by
      have hcont_e : ContinuousOn (fun q : E_par × Euc 2 => e.symm (H q))
          (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
        e.continuousOn_symm.comp (hH_cd.continuousOn.mono (hbox_sub.trans Set.inter_subset_left))
          (fun q hq => (hbox_sub hq).2.1)
      exact hcont_e.congr hg_eq_esymm
    have hcd_g : ContDiffOn ℝ ∞ (fun q : E_par × Euc 2 => e_a (g q.1 q.2))
        (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) := hF_cd.congr hF_eq
    have hfd_g : ContinuousOn (fun q : E_par × Euc 2 => fderiv ℝ (e_a ∘ g q.1) q.2)
        (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) := by
      have hfdF_cont : ContinuousOn (fderiv ℝ F) (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
        (hF_cd.fderiv_of_isOpen hbox_open (m := 0) (by simp)).continuousOn
      have hcomp_cont : ContinuousOn (fun q : E_par × Euc 2 =>
          (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ E_par (Euc 2)))
          (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
        ((ContinuousLinearMap.compL ℝ (Euc 2) (E_par × Euc 2) Euc4).flip
          (ContinuousLinearMap.inr ℝ E_par (Euc 2))).continuous.comp_continuousOn hfdF_cont
      refine hcomp_cont.congr fun q hq => ?_
      have hF_diff : DifferentiableAt ℝ F q :=
        (hF_cd.contDiffAt (hbox_open.mem_nhds hq)).differentiableAt (by simp)
      have hinj_fd : HasFDerivAt (fun z : Euc 2 => (q.1, z)) (ContinuousLinearMap.inr ℝ E_par (Euc 2)) q.2 :=
        (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
      have hev : (e_a ∘ g q.1) =ᶠ[𝓝 q.2] fun z => F (q.1, z) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hq.2] with z hz
        exact hF_eq (q.1, z) ⟨hq.1, hz⟩
      exact ((hF_diff.hasFDerivAt.comp q.2 hinj_fd).congr_of_eventuallyEq hev).fderiv
    exact ⟨ρ_q, ρ_q, hρq_pos, hρq_pos, hball_sub_U, hsrc_ok, hcont_g, hcd_g, hfd_g⟩
  · -- Case 2: `a ∉ ball c (2 * ρ)` ⇒ `a ∉ closedBall c (7 * ρ / 4)` ⇒ `g p z = f z` identically near `a`!
    have ha_out : a ∉ Metric.closedBall c (7 * ρ / 4) := fun h =>
      ha2 (Metric.closedBall_subset_ball (by linarith) h)
    let U_loc : Set (Euc 2) := (U ∩ f ⁻¹' e_a.source) ∩ (Metric.closedBall c (7 * ρ / 4))ᶜ
    have hUloc_open : IsOpen U_loc :=
      (hf.continuousOn.isOpen_inter_preimage hU e_a.open_source).inter isClosed_closedBall.isOpen_compl
    have ha_loc : a ∈ U_loc := ⟨⟨haU, hfa_src⟩, ha_out⟩
    obtain ⟨r_a, hra_pos, hra_sub⟩ := Metric.isOpen_iff.mp hUloc_open a ha_loc
    have hg_eq_f : ∀ p : E_par, ∀ z ∈ Metric.ball a r_a, g p z = f z := by
      intro p z hz
      have hz_out : z ∉ Metric.closedBall c (7 * ρ / 4) := (hra_sub hz).2
      dsimp only [g, chartLocPertParam, chartLocPert]
      split_ifs with hW
      · have hb0 : b z = 0 := by
          apply b.zero_of_le_dist; change 7 * ρ / 4 ≤ dist z c
          by_contra hlt; push Not at hlt; exact hz_out (Metric.mem_closedBall.mpr hlt.le)
        rw [hb0, zero_smul, add_zero]
        exact e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall hW, rfl⟩)
      · rfl
    have heaf_cd : ContDiffOn ℝ ∞ (e_a ∘ f) (Metric.ball a r_a) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas hea).comp
          (hf.mono (fun z hz => (hra_sub hz).1.1)) (fun z hz => (hra_sub hz).1.2))
    refine ⟨1, r_a, zero_lt_one, hra_pos, fun z hz => (hra_sub hz).1.1,
      fun p _ z hz => by show g p z ∈ e_a.source; rw [hg_eq_f p z hz]; exact (hra_sub hz).1.2,
      ?_, ?_, ?_⟩
    · exact (hf.continuousOn.mono (fun z hz => (hra_sub hz).1.1)).comp continuousOn_snd (fun _ hq => (by exact hq.2))
        |>.congr fun q hq => hg_eq_f q.1 q.2 hq.2
    · exact (heaf_cd.comp contDiffOn_snd (fun _ hq => (by exact hq.2))).congr fun q hq => by
        show e_a (g q.1 q.2) = e_a (f q.2); rw [hg_eq_f q.1 q.2 hq.2]
    · have hfd_cont : ContinuousOn (fun q : E_par × Euc 2 => fderiv ℝ (e_a ∘ f) q.2)
          (Metric.ball (0 : E_par) 1 ×ˢ Metric.ball a r_a) :=
        ((heaf_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn).comp
          continuousOn_snd (fun _ hq => hq.2)
      refine hfd_cont.congr fun q hq => ?_
      have hev : (e_a ∘ g q.1) =ᶠ[𝓝 q.2] (e_a ∘ f) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hq.2] with z hz
        exact congrArg e_a (hg_eq_f q.1 z hz)
      exact hev.fderiv_eq

/-- Stability margin (i): `C^0` closeness on compact `K₀ ⊆ U` for parameterized `chartLocPert`. -/
private lemma exists_chartLocPert_c0_margin {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U K₀ : Set (Euc 2)} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : E_par, ‖p‖ < η → ∀ x ∈ K₀,
      dist (chartLocPert e (Metric.ball c (2 * ρ)) f (discLocBump c hρ) (fun z => P (p, z)) x) (f x) < ε := by
  let g : E_par → Euc 2 → M := chartLocPertParam e c hρ f P
  have hpt : ∀ a : Euc 2, ∃ r : ℝ, 0 < r ∧ (a ∈ K₀ → ∃ η : ℝ, 0 < η ∧
      ∀ p : E_par, ‖p‖ < η → ∀ z ∈ Metric.ball a r, dist (g p z) (f z) < ε) := by
    intro a
    by_cases ha : a ∈ K₀
    · obtain ⟨ηa, ra, hηa, hra, hraU, _, hcont, _, _⟩ :=
        chartLocPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hK₀U ha)
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)) (mem_chart_source Euc4 (f a))
      have hdist_cont : ContinuousOn (fun q : E_par × Euc 2 => dist (g q.1 q.2) (f q.2))
          (Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra) :=
        continuous_dist.comp_continuousOn
          (hcont.prodMk ((hf.continuousOn.mono hraU).comp continuousOn_snd (fun _ hq => hq.2)))
      have hopen : IsOpen {q ∈ Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra | dist (g q.1 q.2) (f q.2) < ε} :=
        hdist_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) (isOpen_lt continuous_id continuous_const)
      have h0a : (0, a) ∈ {q ∈ Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra | dist (g q.1 q.2) (f q.2) < ε} := by
        refine ⟨⟨Metric.mem_ball_self hηa, Metric.mem_ball_self hra⟩, ?_⟩
        have hg0 : g 0 a = f a := by
          dsimp only [g, chartLocPertParam, chartLocPert]; split_ifs with hW
          · rw [hP0 a, smul_zero, add_zero]; exact e.left_inv (hcb_src ⟨a, Metric.ball_subset_closedBall hW, rfl⟩)
          · rfl
        rw [hg0, dist_self]; exact hε
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (0, a) h0a
      refine ⟨r, hr_pos, fun _ => ⟨r, hr_pos, fun p hp z hz => ?_⟩⟩
      have hmem : (p, z) ∈ Metric.ball (0, a) r := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
      exact (hr_sub hmem).2
    · exact ⟨1, zero_lt_one, fun h => False.elim (ha h)⟩
  choose r hr_pos hr_spec using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK₀.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (hr_pos a)⟩)
  by_cases hs_ne : s.Nonempty
  · have hη_ex : ∀ a : Euc 2, ∃ η : ℝ, 0 < η ∧ (a ∈ s → ∀ p : E_par, ‖p‖ < η → ∀ z ∈ Metric.ball a (r a), dist (g p z) (f z) < ε) := by
      intro a
      by_cases has : a ∈ s
      · obtain ⟨η, hη, hspec⟩ := hr_spec a (hs_sub has)
        exact ⟨η, hη, fun _ => hspec⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (has h)⟩
    choose η_a hηa_pos hηa_spec using hη_ex
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
    let η := sFin.inf' hsFin_ne η_a
    refine ⟨η, (Finset.lt_inf'_iff hsFin_ne).mpr fun a _ => hηa_pos a, fun p hp x hx => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
    have hη_le : η ≤ η_a a := Finset.inf'_le η_a (hs_fin.mem_toFinset.mpr has)
    exact hηa_spec a has p (lt_of_lt_of_le hp hη_le) x hxa
  · refine ⟨1, zero_lt_one, fun _ _ x hx => False.elim ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, _⟩
    exact hs_ne ⟨a, has⟩

/-- Stability margin (ii): immersion preservation on compact `K_imm ⊆ U`. -/
private lemma exists_chartLocPert_immersion_margin {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U K_imm : Set (Euc 2)} (hU : IsOpen U) (hK : IsCompact K_imm) (hKU : K_imm ⊆ U)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (himm : ∀ x ∈ K_imm, IsManifoldImmersionAt 2 4 f x)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : E_par, ‖p‖ < η →
      (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (discLocBump c hρ x) • P (p, x) ∈ e.target) →
      ∀ x ∈ K_imm, IsManifoldImmersionAt 2 4
        (chartLocPert e (Metric.ball c (2 * ρ)) f (discLocBump c hρ) (fun z => P (p, z))) x := by
  let g : E_par → Euc 2 → M := chartLocPertParam e c hρ f P
  have hpt : ∀ a : Euc 2, ∃ r : ℝ, 0 < r ∧ (a ∈ K_imm → ∃ η : ℝ, 0 < η ∧
      ∀ p : E_par, ‖p‖ < η →
        (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (discLocBump c hρ x) • P (p, x) ∈ e.target) →
        ∀ z ∈ Metric.ball a r, IsManifoldImmersionAt 2 4 (g p) z) := by
    intro a
    by_cases ha : a ∈ K_imm
    · let ea := chartAt Euc4 (f a)
      have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
        IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)
      obtain ⟨ηa, ra, hηa, hra, hraU, hsrc, _, _, hfd_cont⟩ :=
        chartLocPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hKU ha) hea (mem_chart_source Euc4 (f a))
      -- Lower bound `m > 0` for `‖fderiv (ea ∘ f) a u‖` on unit circle `S¹`!
      let L : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (ea ∘ f) a
      have hL_inj : Function.Injective L := himm a ha
      have hS_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty := ⟨mn_e0, by simp [mn_e0, PiLp.norm_single]⟩
      obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_isMinOn hS_ne
        (continuous_norm.comp L.continuous).continuousOn
      have hm_pos : 0 < ‖L u₀‖ := by
        refine norm_pos_iff.mpr fun h0 => ?_
        have hu0 : u₀ = 0 := (injective_iff_map_eq_zero _).mp hL_inj u₀ h0
        have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S
        rw [hu0, norm_zero] at h1; norm_num at h1
      have hL_lb : ∀ u : Euc 2, ‖L u₀‖ * ‖u‖ ≤ ‖L u‖ := fun u => by
        by_cases hu : u = 0
        · subst hu; simp
        · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
          have hunit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Euc 2) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
              inv_mul_cancel₀ hpos.ne']
          have h1 : ‖L u₀‖ ≤ ‖L (‖u‖⁻¹ • u)‖ := hu₀_min hunit
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div,
            le_div_iff₀ hpos] at h1
          exact h1
      -- Open neighborhood of `(0, a)` where `‖fderiv (ea ∘ g p) z - L‖ < ‖L u₀‖ / 2`!
      have hg0_fd : fderiv ℝ (ea ∘ g 0) a = L := by
        have hev : (ea ∘ g 0) =ᶠ[𝓝 a] (ea ∘ f) := Filter.Eventually.of_forall fun z => by
          dsimp only [g, chartLocPertParam, chartLocPert, Function.comp_apply]
          split_ifs with hW
          · rw [hP0 z, smul_zero, add_zero, e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall hW, rfl⟩)]
          · rfl
        exact hev.fderiv_eq
      have hopen_fd : IsOpen {q ∈ Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra |
          ‖fderiv ℝ (ea ∘ g q.1) q.2 - L‖ < ‖L u₀‖ / 2} :=
        (continuous_norm.comp_continuousOn (hfd_cont.sub continuousOn_const)).isOpen_inter_preimage
          (Metric.isOpen_ball.prod Metric.isOpen_ball) (isOpen_lt continuous_id continuous_const)
      have h0a_fd : (0, a) ∈ {q ∈ Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra |
          ‖fderiv ℝ (ea ∘ g q.1) q.2 - L‖ < ‖L u₀‖ / 2} :=
        ⟨⟨Metric.mem_ball_self hηa, Metric.mem_ball_self hra⟩, by rw [hg0_fd, sub_self, norm_zero]; positivity⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_fd (0, a) h0a_fd
      refine ⟨r, hr_pos, fun _ => ⟨r, hr_pos, fun p hp htgt z hz => ?_⟩⟩
      have hqz : (p, z) ∈ Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra ∧
          ‖fderiv ℝ (ea ∘ g p) z - L‖ < ‖L u₀‖ / 2 := by
        have hmem : (p, z) ∈ Metric.ball (0, a) r := by
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
        exact hr_sub hmem
      have hP_sm_p : ContDiff ℝ ∞ (fun w => P (p, w)) := hP_sm.comp (contDiff_const.prodMk contDiff_id)
      have hgp_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (g p) U :=
        (chartLocPert_smooth hU hf he hρ hcb_U hcb_src hP_sm_p htgt).1
      rw [isManifoldImmersionAt_iff_chart (hgp_sm.contMDiffAt (hU.mem_nhds (hraU hqz.1.2))) hea (hsrc p hqz.1.1 z hqz.1.2)]
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hu' : fderiv ℝ (ea ∘ g p) z u = 0 := hu
      by_contra hu0
      have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hsub : L u = -(fderiv ℝ (ea ∘ g p) z - L) u := by
        simp only [sub_apply, hu', zero_sub, neg_neg]
      have hle : ‖L u‖ ≤ ‖fderiv ℝ (ea ∘ g p) z - L‖ * ‖u‖ := by
        rw [hsub, norm_neg]; exact ContinuousLinearMap.le_opNorm _ _
      have hlb := hL_lb u
      nlinarith
    · exact ⟨1, zero_lt_one, fun h => False.elim (ha h)⟩
  choose r hr_pos hr_spec using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (hr_pos a)⟩)
  by_cases hs_ne : s.Nonempty
  · have hη_ex : ∀ a : Euc 2, ∃ η : ℝ, 0 < η ∧ (a ∈ s → ∀ p : E_par, ‖p‖ < η →
        (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (discLocBump c hρ x) • P (p, x) ∈ e.target) →
        ∀ z ∈ Metric.ball a (r a), IsManifoldImmersionAt 2 4 (g p) z) := by
      intro a
      by_cases has : a ∈ s
      · obtain ⟨η, hη, hspec⟩ := hr_spec a (hs_sub has); exact ⟨η, hη, fun _ => hspec⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (has h)⟩
    choose η_a hηa_pos hηa_spec using hη_ex
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
    let η := sFin.inf' hsFin_ne η_a
    refine ⟨η, (Finset.lt_inf'_iff hsFin_ne).mpr fun a _ => hηa_pos a, fun p hp htgt x hx => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
    have hη_le : η ≤ η_a a := Finset.inf'_le η_a (hs_fin.mem_toFinset.mpr has)
    exact hηa_spec a has p (lt_of_lt_of_le hp hη_le) htgt x hxa
  · refine ⟨1, zero_lt_one, fun _ _ _ x hx => False.elim ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, _⟩
    exact hs_ne ⟨a, has⟩

/-- Stability margin (iii): quantitative uniform local injectivity + preservation under small
`chartLocPert` on compact `K₀ ⊆ U` via Mean Value Theorem (`Convex.norm_image_sub_le_of_norm_fderiv_le`)! -/
private lemma exists_chartLocPert_local_inj_margin {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U K₀ : Set (Euc 2)} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (himm : ∀ x ∈ K₀, IsManifoldImmersionAt 2 4 f x)
    {R_inj : ℝ} (hloc : ∀ x ∈ K₀, ∀ y ∈ K₀, dist x y ≤ R_inj → f x = f y → x = y)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : E_par, ‖p‖ < η →
      ∀ x ∈ K₀, ∀ y ∈ K₀, dist x y ≤ R_inj →
        chartLocPert e (Metric.ball c (2 * ρ)) f (discLocBump c hρ) (fun z => P (p, z)) x =
        chartLocPert e (Metric.ball c (2 * ρ)) f (discLocBump c hρ) (fun z => P (p, z)) y →
        x = y := by
  let g : E_par → Euc 2 → M := chartLocPertParam e c hρ f P
  -- Step 1: Local MVT injectivity on `Metric.ball a r_a` for all `‖p‖ < η_a`!
  have hpt : ∀ a : Euc 2, ∃ r : ℝ, 0 < r ∧ (a ∈ K₀ → ∃ η : ℝ, 0 < η ∧
      ∀ p : E_par, ‖p‖ < η → ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r, g p x = g p y → x = y) := by
    intro a
    by_cases ha : a ∈ K₀
    · let ea := chartAt Euc4 (f a)
      have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
        IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)
      obtain ⟨ηa, ra, hηa, hra, _, _, _, hcd_joint, hfd_cont⟩ :=
        chartLocPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hK₀U ha) hea (mem_chart_source Euc4 (f a))
      let L : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (ea ∘ f) a
      have hL_inj : Function.Injective L := himm a ha
      have hS_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty := ⟨mn_e0, by simp [mn_e0, PiLp.norm_single]⟩
      obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_isMinOn hS_ne
        (continuous_norm.comp L.continuous).continuousOn
      have hm_pos : 0 < ‖L u₀‖ := by
        refine norm_pos_iff.mpr fun h0 => ?_
        have hu0 : u₀ = 0 := (injective_iff_map_eq_zero _).mp hL_inj u₀ h0
        have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S
        rw [hu0, norm_zero] at h1; norm_num at h1
      have hL_lb : ∀ u : Euc 2, ‖L u₀‖ * ‖u‖ ≤ ‖L u‖ := fun u => by
        by_cases hu : u = 0
        · subst hu; simp
        · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
          have hunit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Euc 2) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
              inv_mul_cancel₀ hpos.ne']
          have h1 : ‖L u₀‖ ≤ ‖L (‖u‖⁻¹ • u)‖ := hu₀_min hunit
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div,
            le_div_iff₀ hpos] at h1
          exact h1
      have hg0_fd : fderiv ℝ (ea ∘ g 0) a = L := by
        have hev : (ea ∘ g 0) =ᶠ[𝓝 a] (ea ∘ f) := Filter.Eventually.of_forall fun z => by
          dsimp only [g, chartLocPertParam, chartLocPert, Function.comp_apply]
          split_ifs with hW
          · rw [hP0 z, smul_zero, add_zero, e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall hW, rfl⟩)]
          · rfl
        exact hev.fderiv_eq
      have hopen_fd : IsOpen {q ∈ Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra |
          ‖fderiv ℝ (ea ∘ g q.1) q.2 - L‖ < ‖L u₀‖ / 2} :=
        (continuous_norm.comp_continuousOn (hfd_cont.sub continuousOn_const)).isOpen_inter_preimage
          (Metric.isOpen_ball.prod Metric.isOpen_ball) (isOpen_lt continuous_id continuous_const)
      have h0a_fd : (0, a) ∈ {q ∈ Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra |
          ‖fderiv ℝ (ea ∘ g q.1) q.2 - L‖ < ‖L u₀‖ / 2} :=
        ⟨⟨Metric.mem_ball_self hηa, Metric.mem_ball_self hra⟩, by rw [hg0_fd, sub_self, norm_zero]; positivity⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_fd (0, a) h0a_fd
      refine ⟨r, hr_pos, fun _ => ⟨r, hr_pos, fun p hp x hx y hy hEq => ?_⟩⟩
      let H_p : Euc 2 → Euc4 := fun z => ea (g p z) - L z
      have hHp_diff : ∀ z ∈ Metric.ball a r, DifferentiableAt ℝ H_p z := by
        intro z hz
        have hmem : (p, z) ∈ Metric.ball (0, a) r := by
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
        have hqz := (hr_sub hmem).1
        have hcd_z : ContDiffAt ℝ ∞ (ea ∘ g p) z :=
          (hcd_joint.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hqz)).comp z
            (contDiffAt_const.prodMk contDiffAt_id)
        exact (hcd_z.differentiableAt (by simp)).sub L.differentiableAt
      have hHp_bd : ∀ z ∈ Metric.ball a r, ‖fderiv ℝ H_p z‖ ≤ ‖L u₀‖ / 2 := by
        intro z hz
        have hmem : (p, z) ∈ Metric.ball (0, a) r := by
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
        have hqz := hr_sub hmem
        have hcd_z : ContDiffAt ℝ ∞ (ea ∘ g p) z :=
          (hcd_joint.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hqz.1)).comp z
            (contDiffAt_const.prodMk contDiffAt_id)
        have hfd_Hp : fderiv ℝ H_p z = fderiv ℝ (ea ∘ g p) z - L :=
          ((hcd_z.differentiableAt (by simp)).hasFDerivAt.sub L.hasFDerivAt).fderiv
        rw [hfd_Hp]
        exact hqz.2.le
      have hmvt := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le hHp_diff hHp_bd hy hx
      have hsub_eq : H_p x - H_p y = -(L (x - y)) := by
        dsimp only [H_p]; rw [hEq, map_sub]; abel
      rw [hsub_eq, norm_neg] at hmvt
      have hlb := hL_lb (x - y)
      have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    · exact ⟨1, zero_lt_one, fun h => False.elim (ha h)⟩
  choose r hr_pos hr_spec using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK₀.elim_finite_subcover_image
    (fun a _ => Metric.isOpen_ball) (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (half_pos (hr_pos a))⟩)
  by_cases hs_ne : s.Nonempty
  · have hη_ex : ∀ a : Euc 2, ∃ η : ℝ, 0 < η ∧ (a ∈ s → ∀ p : E_par, ‖p‖ < η →
        ∀ x ∈ Metric.ball a (r a), ∀ y ∈ Metric.ball a (r a), g p x = g p y → x = y) := by
      intro a
      by_cases has : a ∈ s
      · obtain ⟨η, hη, hspec⟩ := hr_spec a (hs_sub has); exact ⟨η, hη, fun _ => hspec⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (has h)⟩
    choose η_a hηa_pos hηa_spec using hη_ex
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
    let r_min : ℝ := (sFin.inf' hsFin_ne r) / 2
    have hrmin_pos : 0 < r_min := half_pos ((Finset.lt_inf'_iff hsFin_ne).mpr fun a _ => hr_pos a)
    let η_loc : ℝ := sFin.inf' hsFin_ne η_a
    have hηloc_pos : 0 < η_loc := (Finset.lt_inf'_iff hsFin_ne).mpr fun a _ => hηa_pos a
    -- Step 2: Compact far band `{(x, y) ∈ K₀ × K₀ | r_min ≤ dist x y ∧ dist x y ≤ R_inj}`!
    let P_far : Set (Euc 2 × Euc 2) := {q ∈ K₀ ×ˢ K₀ | r_min ≤ dist q.1 q.2 ∧ dist q.1 q.2 ≤ R_inj}
    have hP_cl : IsClosed P_far :=
      (hK₀.isClosed.prod hK₀.isClosed).inter
        ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).inter
          (isClosed_le (continuous_fst.dist continuous_snd) continuous_const))
    have hP_cpt : IsCompact P_far := (hK₀.prod hK₀).of_isClosed_subset hP_cl (fun _ hq => hq.1)
    have hε_far : ∃ ε_far : ℝ, 0 < ε_far ∧ ∀ q ∈ P_far, ε_far ≤ dist (f q.1) (f q.2) := by
      by_cases hPne : P_far.Nonempty
      · have hd_cont : ContinuousOn (fun q : Euc 2 × Euc 2 => dist (f q.1) (f q.2)) P_far :=
          continuous_dist.comp_continuousOn
            (((hf.continuousOn.mono hK₀U).comp continuousOn_fst (fun _ hq => (by exact hq.1.1))).prodMk
              ((hf.continuousOn.mono hK₀U).comp continuousOn_snd (fun _ hq => (by exact hq.1.2))))
        obtain ⟨q₀, hq₀, hq₀_min⟩ := hP_cpt.exists_isMinOn hPne hd_cont
        have hpos : 0 < dist (f q₀.1) (f q₀.2) := by
          rw [dist_pos]
          intro hEq
          have hxy := hloc q₀.1 hq₀.1.1 q₀.2 hq₀.1.2 hq₀.2.2 hEq
          have : dist q₀.1 q₀.2 = 0 := by rw [hxy, dist_self]
          linarith [hq₀.2.1]
        exact ⟨dist (f q₀.1) (f q₀.2), hpos, fun q hq => hq₀_min hq⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hPne
        exact ⟨1, zero_lt_one, fun q hq => False.elim (by rw [hPne] at hq; exact hq)⟩
    obtain ⟨ε_far, hεfar_pos, hεfar_le⟩ := hε_far
    obtain ⟨η_c0, hηc0_pos, hηc0_spec⟩ :=
      exists_chartLocPert_c0_margin hU hK₀ hK₀U hf he hρ hcb_U hcb_src hP_sm hP0 (by positivity : 0 < ε_far / 3)
    refine ⟨min η_loc η_c0, lt_min hηloc_pos hηc0_pos, fun p hp x hx y hy hxy_le hEq => ?_⟩
    by_cases hclose : dist x y < r_min
    · rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
      have hra_le : r_min ≤ r a / 2 := by
        have := Finset.inf'_le r (hs_fin.mem_toFinset.mpr has); dsimp [r_min]; linarith
      have hx_in : x ∈ Metric.ball a (r a) := Metric.ball_subset_ball (by linarith [hr_pos a]) hxa
      have hy_in : y ∈ Metric.ball a (r a) := by
        rw [Metric.mem_ball] at hxa ⊢
        calc dist y a ≤ dist y x + dist x a := dist_triangle _ _ _
          _ = dist x y + dist x a := by rw [dist_comm y x]
          _ < r_min + r a / 2 := add_lt_add hclose hxa
          _ ≤ r a := by linarith
      have hη_le : η_loc ≤ η_a a := Finset.inf'_le η_a (hs_fin.mem_toFinset.mpr has)
      exact hηa_spec a has p (lt_of_lt_of_le (lt_of_lt_of_le hp (min_le_left _ _)) hη_le) x hx_in y hy_in hEq
    · push Not at hclose
      exfalso
      have hfar : ε_far ≤ dist (f x) (f y) := hεfar_le (x, y) ⟨⟨hx, hy⟩, hclose, hxy_le⟩
      have h1 : dist (g p x) (f x) < ε_far / 3 := hηc0_spec p (lt_of_lt_of_le hp (min_le_right _ _)) x hx
      have h2 : dist (g p y) (f y) < ε_far / 3 := hηc0_spec p (lt_of_lt_of_le hp (min_le_right _ _)) y hy
      have hEq' : g p x = g p y := hEq
      have htri : dist (f x) (f y) ≤ dist (f x) (g p x) + dist (g p y) (f y) := by
        rw [← hEq']; exact dist_triangle _ _ _
      rw [dist_comm (f x) (g p x)] at htri
      linarith
  · refine ⟨1, zero_lt_one, fun _ _ x hx _ _ _ _ => False.elim ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, _⟩
    exact hs_ne ⟨a, has⟩

/-- Continuous determinant of a `4 × 4` CLM `Euc4 →L[ℝ] Euc4`. -/
private lemma mn_continuous_clm_det_4 :
    Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
  have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
      fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap) := by
    funext L; exact (LinearMap.det_toMatrix _ L.toLinearMap).symm
  rw [hEq]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have hentry : (fun L : Euc4 →L[ℝ] Euc4 =>
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap i j) =
      fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ j) i := by
    funext L; simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
  rw [hentry]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.basisFun (Fin 4) ℝ j)).continuous

/-- Stability margin (iv): transversality preservation on a compact pair `B₁ × B₂` under small
`chartLocPert`! -/
private lemma exists_chartLocPert_transverse_margin {E_par : Type*} [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U B₁ B₂ : Set (Euc 2)} (hU : IsOpen U) (hB₁ : IsCompact B₁) (hB₂ : IsCompact B₂)
    (hB₁U : B₁ ⊆ U) (hB₂U : B₂ ⊆ U)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (htr : ∀ x ∈ B₁, ∀ y ∈ B₂, IsManifoldTransverseAt 4 f f x y)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_U : Metric.closedBall c (2 * ρ) ⊆ U)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : E_par, ‖p‖ < η →
      (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (discLocBump c hρ x) • P (p, x) ∈ e.target) →
      ∀ x ∈ B₁, ∀ y ∈ B₂, IsManifoldTransverseAt 4
        (chartLocPert e (Metric.ball c (2 * ρ)) f (discLocBump c hρ) (fun z => P (p, z)))
        (chartLocPert e (Metric.ball c (2 * ρ)) f (discLocBump c hρ) (fun z => P (p, z))) x y := by
  let g : E_par → Euc 2 → M := chartLocPertParam e c hρ f P
  have hg0 : ∀ z, g 0 z = f z := fun z => by
    dsimp only [g, chartLocPertParam, chartLocPert]; split_ifs with hW
    · rw [hP0 z, smul_zero, add_zero]; exact e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall hW, rfl⟩)
    · rfl
  have hpt : ∀ ab : Euc 2 × Euc 2, ∃ r : ℝ, 0 < r ∧ (ab ∈ B₁ ×ˢ B₂ → ∃ η : ℝ, 0 < η ∧
      ∀ p : E_par, ‖p‖ < η →
        (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (discLocBump c hρ x) • P (p, x) ∈ e.target) →
        ∀ xy ∈ Metric.ball ab r, IsManifoldTransverseAt 4 (g p) (g p) xy.1 xy.2) := by
    rintro ⟨a, b⟩
    by_cases hab : (a, b) ∈ B₁ ×ˢ B₂
    · by_cases hEq : f a = f b
      · -- Case 1: `f a = f b` — chart determinant is nonzero at `(0, a, b)` and continuous!
        let ea := chartAt Euc4 (f a)
        have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
          IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)
        have ha_src : f a ∈ ea.source := mem_chart_source Euc4 (f a)
        have hb_src : f b ∈ ea.source := hEq ▸ ha_src
        obtain ⟨η1, r1, hη1, hr1, hr1U, hsrc1, _, _, hfd1⟩ :=
          chartLocPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hB₁U hab.1) hea ha_src
        obtain ⟨η2, r2, hη2, hr2, hr2U, hsrc2, _, _, hfd2⟩ :=
          chartLocPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hB₂U hab.2) hea hb_src
        let η0 : ℝ := min η1 η2
        let r0 : ℝ := min r1 r2
        let dom : Set (E_par × (Euc 2 × Euc 2)) := Metric.ball (0 : E_par) η0 ×ˢ Metric.ball (a, b) r0
        have hdom_open : IsOpen dom := Metric.isOpen_ball.prod Metric.isOpen_ball
        have htd_cont : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) =>
            LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (ea ∘ g q.1) (ea ∘ g q.1) q.2.1 q.2.2).toLinearMap) dom := by
          have hmap1 : MapsTo (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) dom
              (Metric.ball (0 : E_par) η1 ×ˢ Metric.ball a r1) := fun q hq =>
            ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1,
              Metric.ball_subset_ball (min_le_left _ _)
                (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hq.2)))⟩
          have hmap2 : MapsTo (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.2)) dom
              (Metric.ball (0 : E_par) η2 ×ˢ Metric.ball b r2) := fun q hq =>
            ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1,
              Metric.ball_subset_ball (min_le_right _ _)
                (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_right _ _) (Metric.mem_ball.mp hq.2)))⟩
          have hproj1_cont : Continuous (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) :=
            continuous_fst.prodMk (continuous_fst.comp continuous_snd)
          have hproj2_cont : Continuous (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.2)) :=
            continuous_fst.prodMk (continuous_snd.comp continuous_snd)
          have hfd1' : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => fderiv ℝ (ea ∘ g q.1) q.2.1) dom :=
            ContinuousOn.comp (g := fun p : E_par × Euc 2 => fderiv ℝ (ea ∘ g p.1) p.2)
              (f := fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) hfd1 hproj1_cont.continuousOn hmap1
          have hfd2' : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => fderiv ℝ (ea ∘ g q.1) q.2.2) dom :=
            ContinuousOn.comp (g := fun p : E_par × Euc 2 => fderiv ℝ (ea ∘ g p.1) p.2)
              (f := fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.2)) hfd2 hproj2_cont.continuousOn hmap2
          have h1 : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) =>
              (fderiv ℝ (ea ∘ g q.1) q.2.1).comp (projLeft (rfl : 2 + 2 = 4))) dom :=
            ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projLeft (rfl : 2 + 2 = 4))).continuous.comp_continuousOn hfd1'
          have h2 : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) =>
              (fderiv ℝ (ea ∘ g q.1) q.2.2).comp (projRight (rfl : 2 + 2 = 4))) dom :=
            ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projRight (rfl : 2 + 2 = 4))).continuous.comp_continuousOn hfd2'
          exact mn_continuous_clm_det_4.comp_continuousOn (h1.add h2)
        have hdet0 : LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (ea ∘ g 0) (ea ∘ g 0) a b).toLinearMap ≠ 0 := by
          have hfg : ea ∘ g 0 = ea ∘ f := funext fun z => congrArg ea (hg0 z)
          rw [hfg, det_ne_zero_iff_range_eq_top, transverseDiffMap, range_add_comp_proj]
          exact htr a hab.1 b hab.2 hEq
        have hopen_nz : IsOpen {q ∈ dom | LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (ea ∘ g q.1) (ea ∘ g q.1) q.2.1 q.2.2).toLinearMap ≠ 0} :=
          htd_cont.isOpen_inter_preimage hdom_open isOpen_ne
        have h0ab : (0, (a, b)) ∈ {q ∈ dom | LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (ea ∘ g q.1) (ea ∘ g q.1) q.2.1 q.2.2).toLinearMap ≠ 0} :=
          ⟨⟨Metric.mem_ball_self (lt_min hη1 hη2), Metric.mem_ball_self (lt_min hr1 hr2)⟩, hdet0⟩
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_nz (0, (a, b)) h0ab
        refine ⟨r, hr_pos, fun _ => ⟨r, hr_pos, fun p hp htgt xy hxy => ?_⟩⟩
        have hmem_ball : (p, xy) ∈ Metric.ball (0, (a, b)) r := by
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hxy)
        have hq := hr_sub hmem_ball
        have hx1 : xy.1 ∈ Metric.ball a r1 :=
          Metric.ball_subset_ball (min_le_left _ _) (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hq.1.2)))
        have hy2 : xy.2 ∈ Metric.ball b r2 :=
          Metric.ball_subset_ball (min_le_right _ _) (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_right _ _) (Metric.mem_ball.mp hq.1.2)))
        have hp1 : p ∈ Metric.ball (0 : E_par) η1 := Metric.ball_subset_ball (min_le_left _ _) hq.1.1
        have hp2 : p ∈ Metric.ball (0 : E_par) η2 := Metric.ball_subset_ball (min_le_right _ _) hq.1.1
        have hP_sm_p : ContDiff ℝ ∞ (fun w => P (p, w)) := hP_sm.comp (contDiff_const.prodMk contDiff_id)
        have hgp_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (g p) U :=
          (chartLocPert_smooth hU hf he hρ hcb_U hcb_src hP_sm_p htgt).1
        rw [isManifoldTransverseAt_iff_chart
          (hgp_sm.contMDiffAt (hU.mem_nhds (hr1U hx1)))
          (hgp_sm.contMDiffAt (hU.mem_nhds (hr2U hy2)))
          hea (hsrc1 p hp1 xy.1 hx1) (hsrc2 p hp2 xy.2 hy2)]
        intro _
        rw [← range_add_comp_proj (rfl : 2 + 2 = 4), ← det_ne_zero_iff_range_eq_top]
        exact hq.2
      · -- Case 2: `f a ≠ f b` — disjoint open neighborhoods preserve `g p x ≠ g p y`!
        obtain ⟨η1, r1, hη1, hr1, _, _, hcont1, _, _⟩ :=
          chartLocPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hB₁U hab.1)
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)) (mem_chart_source Euc4 (f a))
        obtain ⟨η2, r2, hη2, hr2, _, _, hcont2, _, _⟩ :=
          chartLocPert_joint_c1 hU hf he hρ hcb_U hcb_src hP_sm hP0 (hB₂U hab.2)
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f b)) (mem_chart_source Euc4 (f b))
        let dom : Set (E_par × (Euc 2 × Euc 2)) := Metric.ball (0 : E_par) (min η1 η2) ×ˢ Metric.ball (a, b) (min r1 r2)
        have hmap1 : MapsTo (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) dom
            (Metric.ball (0 : E_par) η1 ×ˢ Metric.ball a r1) := fun q hq =>
          ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1,
            Metric.ball_subset_ball (min_le_left _ _)
              (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hq.2)))⟩
        have hmap2 : MapsTo (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.2)) dom
            (Metric.ball (0 : E_par) η2 ×ˢ Metric.ball b r2) := fun q hq =>
          ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1,
            Metric.ball_subset_ball (min_le_right _ _)
              (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_right _ _) (Metric.mem_ball.mp hq.2)))⟩
        have hc1' : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => g q.1 q.2.1) dom :=
          ContinuousOn.comp (g := fun p : E_par × Euc 2 => g p.1 p.2)
            (f := fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1))
            hcont1 (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn hmap1
        have hc2' : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => g q.1 q.2.2) dom :=
          ContinuousOn.comp (g := fun p : E_par × Euc 2 => g p.1 p.2)
            (f := fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.2))
            hcont2 (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn hmap2
        have hd_cont : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => dist (g q.1 q.2.1) (g q.1 q.2.2)) dom :=
          continuous_dist.comp_continuousOn (hc1'.prodMk hc2')
        have hopen_pos : IsOpen {q ∈ dom | 0 < dist (g q.1 q.2.1) (g q.1 q.2.2)} :=
          hd_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) (isOpen_lt continuous_const continuous_id)
        have h0ab : (0, (a, b)) ∈ {q ∈ dom | 0 < dist (g q.1 q.2.1) (g q.1 q.2.2)} :=
          ⟨⟨Metric.mem_ball_self (lt_min hη1 hη2), Metric.mem_ball_self (lt_min hr1 hr2)⟩,
            by rw [hg0 a, hg0 b, dist_pos]; exact hEq⟩
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_pos (0, (a, b)) h0ab
        refine ⟨r, hr_pos, fun _ => ⟨r, hr_pos, fun p hp _ xy hxy hEq_g => False.elim ?_⟩⟩
        have hmem_ball : (p, xy) ∈ Metric.ball (0, (a, b)) r := by
          rw [Metric.mem_ball, Prod.dist_eq]
          exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hxy)
        have hpos := (hr_sub hmem_ball).2
        rw [hEq_g, dist_self] at hpos
        exact lt_irrefl _ hpos
    · exact ⟨1, zero_lt_one, fun h => False.elim (hab h)⟩
  choose r hr_pos hr_spec using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (hB₁.prod hB₂).elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) (fun ab hab => mem_iUnion₂.mpr ⟨ab, hab, Metric.mem_ball_self (hr_pos ab)⟩)
  by_cases hs_ne : s.Nonempty
  · have hη_ex : ∀ ab : Euc 2 × Euc 2, ∃ η : ℝ, 0 < η ∧ (ab ∈ s → ∀ p : E_par, ‖p‖ < η →
        (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + (discLocBump c hρ x) • P (p, x) ∈ e.target) →
        ∀ xy ∈ Metric.ball ab (r ab), IsManifoldTransverseAt 4 (g p) (g p) xy.1 xy.2) := by
      intro ab
      by_cases habs : ab ∈ s
      · obtain ⟨η, hη, hspec⟩ := hr_spec ab (hs_sub habs); exact ⟨η, hη, fun _ => hspec⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (habs h)⟩
    choose η_ab hηab_pos hηab_spec using hη_ex
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨ab, hab⟩; exact ⟨ab, hs_fin.mem_toFinset.mpr hab⟩
    let η := sFin.inf' hsFin_ne η_ab
    refine ⟨η, (Finset.lt_inf'_iff hsFin_ne).mpr fun ab _ => hηab_pos ab, fun p hp htgt x hx y hy => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov (show (x, y) ∈ B₁ ×ˢ B₂ from ⟨hx, hy⟩)) with ⟨ab, habs, hxy⟩
    have hη_le : η ≤ η_ab ab := Finset.inf'_le η_ab (hs_fin.mem_toFinset.mpr habs)
    exact hηab_spec ab habs p (lt_of_lt_of_le hp hη_le) htgt (x, y) hxy
  · refine ⟨1, zero_lt_one, fun _ _ _ x hx y hy => False.elim ?_⟩
    rcases mem_iUnion₂.mp (hs_cov (show (x, y) ∈ B₁ ×ˢ B₂ from ⟨hx, hy⟩)) with ⟨ab, habs, _⟩
    exact hs_ne ⟨ab, habs⟩

/-- **UNCONDITIONAL WHITNEY 4D GENERIC SELF-TRANSVERSE SURFACE IMMERSION ON ANY SMOOTH 4-MANIFOLD `M`
(`exists_manifold_generic_immersion_2_4`)**:
For **ANY** smooth metrizable 4-manifold `M`, continuous control `r : M → HalfLine`, `δ : ControlRadius`,
closed obstacle `K ⊆ M`, open `U ⊆ Euc 2`, compact `K₀ ⊆ U`, `ContMDiffOn ∞` map `f : Euc 2 → M`
avoiding `K` on `K₀` with `HasControlDiameter r δ (f '' K₀)`, and ANY `ε > 0`, unconditionally
constructs a `C^∞` map `g : Euc 2 → M` and an open `U₁` (`K₀ ⊆ U₁ ⊆ U`) such that:
1. `ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U`,
2. `∀ x ∈ K₀, dist (g x) (f x) < ε` (arbitrarily `C^0`-close!),
3. `Disjoint (g '' K₀) K` and `HasControlDiameter r δ (g '' K₀)`,
4. `∀ x ∈ U₁, IsManifoldImmersionAt 2 4 g x` (smooth immersion on `U₁ ⊇ K₀`!),
5. `∀ x ∈ K₀, ∀ y ∈ K₀, x ≠ y → IsManifoldTransverseAt 4 g g x y` (every double point is transverse!),
6. **`{p : Euc 2 × Euc 2 | p.1 ∈ K₀ ∧ p.2 ∈ K₀ ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite`**! -/
theorem exists_manifold_generic_immersion_2_4
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {K : Set M} (hK : IsClosed K)
    {U K₀ : Set (Euc 2)} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U)
    (hf_disjK : Disjoint (f '' K₀) K)
    (hf_small : HasControlDiameter r δ (f '' K₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Euc 2 → M) (U₁ : Set (Euc 2)),
      IsOpen U₁ ∧ K₀ ⊆ U₁ ∧ U₁ ⊆ U ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U ∧
      (∀ x ∈ K₀, dist (g x) (f x) < ε) ∧
      Disjoint (g '' K₀) K ∧
      HasControlDiameter r δ (g '' K₀) ∧
      (∀ x ∈ U₁, IsManifoldImmersionAt 2 4 g x) ∧
      (∀ x ∈ K₀, ∀ y ∈ K₀, x ≠ y → IsManifoldTransverseAt 4 g g x y) ∧
      {p : Euc 2 × Euc 2 | p.1 ∈ K₀ ∧ p.2 ∈ K₀ ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite := by
  classical
  -- Step 0: Compute `C^0` budget `ε_eff ≤ ε` preserving `Disjoint _ K` and `HasControlDiameter r δ`!
  obtain ⟨ε_ctrl, hε_ctrl_pos, hε_ctrl⟩ :=
    exists_c0_margin_preserve_hasControlDiameter_on hr hK₀ (hf.continuousOn.mono hK₀U) hf_small
  have hεK_ex : ∃ ε_K : ℝ, 0 < ε_K ∧ ∀ x ∈ K₀, Metric.ball (f x) ε_K ⊆ Kᶜ := by
    have hpt : ∀ y : M, ∃ r : ℝ, 0 < r ∧ (y ∈ f '' K₀ → Metric.ball y (2 * r) ⊆ Kᶜ) := by
      intro y
      by_cases hy : y ∈ f '' K₀
      · have hyK : y ∈ Kᶜ := Set.subset_compl_iff_disjoint_right.mpr hf_disjK hy
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hK.isOpen_compl y hyK
        exact ⟨r / 2, half_pos hr_pos, fun _ => by simpa [mul_div_cancel₀] using hr_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
    choose rad hrad_pos hrad_sub using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (hK₀.image_of_continuousOn (hf.continuousOn.mono hK₀U)).elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun y hy => mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hrad_pos y)⟩)
    by_cases hs_ne : s.Nonempty
    · let sFin := hs_fin.toFinset
      have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨y, hy⟩; exact ⟨y, hs_fin.mem_toFinset.mpr hy⟩
      let εK := sFin.inf' hsFin_ne rad
      refine ⟨εK, (Finset.lt_inf'_iff hsFin_ne).mpr fun y _ => hrad_pos y, fun x hx w hw => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨c, hcs, hxc⟩
      have hεc : εK ≤ rad c := Finset.inf'_le rad (hs_fin.mem_toFinset.mpr hcs)
      apply hrad_sub c (hs_sub hcs)
      rw [Metric.mem_ball] at hw hxc ⊢
      calc dist w c ≤ dist w (f x) + dist (f x) c := dist_triangle _ _ _
        _ < εK + rad c := add_lt_add hw hxc
        _ ≤ 2 * rad c := by linarith
    · refine ⟨1, zero_lt_one, fun x hx _ _ => False.elim ?_⟩
      rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨c, hcs, _⟩
      exact hs_ne ⟨c, hcs⟩
  obtain ⟨ε_K, hεK_pos, hεK_sub⟩ := hεK_ex
  let ε_eff : ℝ := min ε (min ε_ctrl ε_K)
  have hεeff_pos : 0 < ε_eff := lt_min hε (lt_min hε_ctrl_pos hεK_pos)
  -- Step 1: Cover `K₀` by finitely many chart-contained balls `(c_i, ρ_i, e_i)` (`i : Fin m`) so
  -- `K₀ ⊆ U₁ ⊆ K₁ ⊆ U` where `U₁ = ⋃ ball c_i ρ_i` and `K₁ = ⋃ closedBall c_i ρ_i`!
  have hcov_pt : ∀ x : Euc 2, ∃ ρ : ℝ, 0 < ρ ∧ (x ∈ K₀ →
      Metric.closedBall x (2 * ρ) ⊆ U ∧
      f '' Metric.closedBall x (2 * ρ) ⊆ (chartAt Euc4 (f x)).source) := by
    intro x
    by_cases hx : x ∈ K₀
    · let ex := chartAt Euc4 (f x)
      have hopen : IsOpen (U ∩ f ⁻¹' ex.source) := hf.continuousOn.isOpen_inter_preimage hU ex.open_source
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x ⟨hK₀U hx, mem_chart_source Euc4 (f x)⟩
      refine ⟨r / 3, by positivity, fun _ => ⟨fun z hz => (hr_sub (Metric.closedBall_subset_ball (by linarith) hz)).1, ?_⟩⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hr_sub (Metric.closedBall_subset_ball (by linarith) hz)).2
    · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
  choose ρ_pt hρpt_pos hρpt_spec using hcov_pt
  obtain ⟨s₁, hs₁_sub, hs₁_fin, hs₁_cov⟩ := hK₀.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hρpt_pos x)⟩)
  let s₁List := hs₁_fin.toFinset.toList
  let m : ℕ := s₁List.length
  let c₁ (i : Fin m) : Euc 2 := s₁List.get i
  have hc₁_mem : ∀ i : Fin m, c₁ i ∈ K₀ := fun i =>
    hs₁_sub (hs₁_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem _ i)))
  let ρ₁ (i : Fin m) : ℝ := ρ_pt (c₁ i)
  have hρ₁_pos : ∀ i : Fin m, 0 < ρ₁ i := fun i => hρpt_pos (c₁ i)
  let e₁ (i : Fin m) : OpenPartialHomeomorph M Euc4 := chartAt Euc4 (f (c₁ i))
  have he₁_max : ∀ i : Fin m, e₁ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := fun i =>
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f (c₁ i))
  have hcb₁_U : ∀ i : Fin m, Metric.closedBall (c₁ i) (2 * ρ₁ i) ⊆ U := fun i =>
    (hρpt_spec (c₁ i) (hc₁_mem i)).1
  have hcb₁_src0 : ∀ i : Fin m, f '' Metric.closedBall (c₁ i) (2 * ρ₁ i) ⊆ (e₁ i).source := fun i =>
    (hρpt_spec (c₁ i) (hc₁_mem i)).2
  let U₁ : Set (Euc 2) := ⋃ i : Fin m, Metric.ball (c₁ i) (ρ₁ i)
  let K₁ : Set (Euc 2) := ⋃ i : Fin m, Metric.closedBall (c₁ i) (ρ₁ i)
  have hU₁_open : IsOpen U₁ := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hK₀_U₁ : K₀ ⊆ U₁ := fun x hx => by
    rcases mem_iUnion₂.mp (hs₁_cov hx) with ⟨a, has, hxa⟩
    have hmem : a ∈ s₁List := Finset.mem_toList.mpr (hs₁_fin.mem_toFinset.mpr has)
    rcases List.mem_iff_get.mp hmem with ⟨i, rfl⟩
    exact mem_iUnion.mpr ⟨i, hxa⟩
  have hU₁_K₁ : U₁ ⊆ K₁ := iUnion_mono fun _ => Metric.ball_subset_closedBall
  have hK₁_U : K₁ ⊆ U := iUnion_subset fun i =>
    (Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos i])).trans (hcb₁_U i)
  -- Step 1b: Finite induction `k = 0..m` making `f` a smooth immersion on `⋃_{j < k} closedBall (c₁ j) (ρ₁ j)`!
  have hind_imm : ∀ k ≤ m, ∃ g : Euc 2 → M,
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U ∧
      (∀ x ∈ K₀, dist (g x) (f x) < (k : ℝ) * (ε_eff / (2 * ((m : ℝ) + 1))) + ε_eff / (4 * ((m : ℝ) + 1))) ∧
      (∀ i : Fin m, g '' Metric.closedBall (c₁ i) (2 * ρ₁ i) ⊆ (e₁ i).source) ∧
      (∀ i : Fin m, i.1 < k → ∀ x ∈ Metric.closedBall (c₁ i) (ρ₁ i), IsManifoldImmersionAt 2 4 g x) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨f, hf, fun x _ => by rw [dist_self]; positivity, hcb₁_src0, fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨g, hg_sm, hg_cl, hg_src, hg_imm⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin m := ⟨k, hk⟩
      let K_prev : Set (Euc 2) := ⋃ j ∈ {j : Fin m | j.1 < k}, Metric.closedBall (c₁ j) (ρ₁ j)
      have hKprev_cpt : IsCompact K_prev :=
        (Set.toFinite {j : Fin m | j.1 < k}).isCompact_biUnion fun _ _ => isCompact_closedBall _ _
      have hKprev_U : K_prev ⊆ U := iUnion₂_subset fun j _ =>
        (Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos j])).trans (hcb₁_U j)
      have hKprev_imm : ∀ x ∈ K_prev, IsManifoldImmersionAt 2 4 g x := fun x hx => by
        rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩; exact hg_imm j hj x hxj
      let P_lin : (Euc4 × Euc4) × Euc 2 → Euc4 := fun q => (q.2 0) • q.1.1 + (q.2 1) • q.1.2
      have hPlin_sm : ContDiff ℝ ∞ P_lin := by
        have h0 : ContDiff ℝ ∞ (fun q : (Euc4 × Euc4) × Euc 2 => q.2 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
        have h1 : ContDiff ℝ ∞ (fun q : (Euc4 × Euc4) × Euc 2 => q.2 1) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
        exact (h0.smul (contDiff_fst.comp contDiff_fst)).add (h1.smul (contDiff_snd.comp contDiff_fst))
      have hPlin0 : ∀ x, P_lin (0, x) = 0 := fun x => by simp [P_lin]
      -- Margins: target, `C^0` on `K₀`, `C^0` to keep all `e₁ j.source`, and immersion on `K_prev`!
      obtain ⟨η_tgt, hηtgt_pos, hηtgt_spec⟩ :=
        exists_chart_target_margin (hg_sm.continuousOn.mono (hcb₁_U idx)) (hg_src idx)
      obtain ⟨η_c0, hηc0_pos, hηc0_spec⟩ :=
        exists_chartLocPert_c0_margin hU hK₀ hK₀U hg_sm (he₁_max idx) (hρ₁_pos idx) (hcb₁_U idx) (hg_src idx)
          hPlin_sm hPlin0 (by positivity : 0 < ε_eff / (2 * ((m : ℝ) + 1)))
      obtain ⟨η_imm, hηimm_pos, hηimm_spec⟩ :=
        exists_chartLocPert_immersion_margin hU hKprev_cpt hKprev_U hg_sm hKprev_imm
          (he₁_max idx) (hρ₁_pos idx) (hcb₁_U idx) (hg_src idx) hPlin_sm hPlin0
      -- Keep `g_next '' closedBall (c₁ j) (2 * ρ₁ j) ⊆ (e₁ j).source` for all `j : Fin m`!
      have hkeep_src : ∀ j : Fin m, ∃ η_j : ℝ, 0 < η_j ∧ ∀ p : Euc4 × Euc4, ‖p‖ < η_j →
          (chartLocPert (e₁ idx) (Metric.ball (c₁ idx) (2 * ρ₁ idx)) g (discLocBump (c₁ idx) (hρ₁_pos idx))
            (fun z => P_lin (p, z))) '' Metric.closedBall (c₁ j) (2 * ρ₁ j) ⊆ (e₁ j).source := by
        intro j
        have hKj_cpt : IsCompact (g '' Metric.closedBall (c₁ j) (2 * ρ₁ j)) :=
          (isCompact_closedBall _ _).image_of_continuousOn (hg_sm.continuousOn.mono (hcb₁_U j))
        have hεj_ex : ∃ εj : ℝ, 0 < εj ∧ ∀ x ∈ Metric.closedBall (c₁ j) (2 * ρ₁ j),
            Metric.ball (g x) εj ⊆ (e₁ j).source := by
          have hpt : ∀ y : M, ∃ r : ℝ, 0 < r ∧ (y ∈ g '' Metric.closedBall (c₁ j) (2 * ρ₁ j) →
              Metric.ball y (2 * r) ⊆ (e₁ j).source) := by
            intro y
            by_cases hy : y ∈ g '' Metric.closedBall (c₁ j) (2 * ρ₁ j)
            · obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (e₁ j).open_source y (hg_src j hy)
              exact ⟨r / 2, half_pos hr, fun _ => by simpa [mul_div_cancel₀] using hrsub⟩
            · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
          choose rad hrad_pos hrad_sub using hpt
          obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hKj_cpt.elim_finite_subcover_image
            (fun _ _ => Metric.isOpen_ball) (fun y hy => mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hrad_pos y)⟩)
          have ht_ne : t.Nonempty := by
            rcases mem_iUnion₂.mp (ht_cov ⟨c₁ j, Metric.mem_closedBall_self (by linarith [hρ₁_pos j]), rfl⟩) with ⟨y, hy, _⟩
            exact ⟨y, hy⟩
          let tFin := ht_fin.toFinset
          have htFin_ne : tFin.Nonempty := by rcases ht_ne with ⟨y, hy⟩; exact ⟨y, ht_fin.mem_toFinset.mpr hy⟩
          let εj := tFin.inf' htFin_ne rad
          refine ⟨εj, (Finset.lt_inf'_iff htFin_ne).mpr fun y _ => hrad_pos y, fun x hx w hw => ?_⟩
          rcases mem_iUnion₂.mp (ht_cov ⟨x, hx, rfl⟩) with ⟨v, hvt, hxv⟩
          have hεv : εj ≤ rad v := Finset.inf'_le rad (ht_fin.mem_toFinset.mpr hvt)
          apply hrad_sub v (ht_sub hvt)
          rw [Metric.mem_ball] at hw hxv ⊢
          calc dist w v ≤ dist w (g x) + dist (g x) v := dist_triangle _ _ _
            _ < εj + rad v := add_lt_add hw hxv
            _ ≤ 2 * rad v := by linarith
        obtain ⟨εj, hεj_pos, hεj_sub⟩ := hεj_ex
        obtain ⟨ηj, hηj_pos, hηj_spec⟩ :=
          exists_chartLocPert_c0_margin hU (isCompact_closedBall (c₁ j) (2 * ρ₁ j)) (hcb₁_U j)
            hg_sm (he₁_max idx) (hρ₁_pos idx) (hcb₁_U idx) (hg_src idx) hPlin_sm hPlin0 hεj_pos
        refine ⟨ηj, hηj_pos, fun p hp => ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact hεj_sub x hx (hηj_spec p hp x hx)
      choose η_src hηsrc_pos hηsrc_spec using hkeep_src
      let η_all_src : ℝ := (Finset.univ : Finset (Fin m)).inf' ⟨idx, Finset.mem_univ idx⟩ η_src
      have hηallsrc_pos : 0 < η_all_src := (Finset.lt_inf'_iff _).mpr fun j _ => hηsrc_pos j
      let M_b : ℝ := ‖c₁ idx‖ + 2 * ρ₁ idx + 1
      have hMb_pos : 0 < M_b := by dsimp [M_b]; linarith [norm_nonneg (c₁ idx), hρ₁_pos idx]
      let η_step : ℝ := min (min η_c0 η_imm) (min η_all_src (η_tgt / (4 * M_b)))
      have hηstep_pos : 0 < η_step := lt_min (lt_min hηc0_pos hηimm_pos) (lt_min hηallsrc_pos (by positivity))
      -- Apply Whitney linear immersion perturbation on `Metric.ball (c₁ idx) (5 * ρ₁ idx / 4)`!
      have heg_cd : ContDiffOn ℝ ∞ (e₁ idx ∘ g) (Metric.ball (c₁ idx) (5 * ρ₁ idx / 4)) :=
        contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (he₁_max idx)).comp
            (hg_sm.mono ((Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos idx]))).trans (hcb₁_U idx)))
            (fun z hz => hg_src idx ⟨z, Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by linarith [hρ₁_pos idx]) hz), rfl⟩))
      obtain ⟨v₀, v₁, hv₀, hv₁, hlin_imm⟩ :=
        exists_small_linear_immersion_perturbation_2_4 Metric.isOpen_ball (heg_cd.of_le (by simp)) hηstep_pos
      let p : Euc4 × Euc4 := (v₀, v₁)
      have hp_norm : ‖p‖ < η_step := max_lt hv₀ hv₁
      have hp_tgt : ∀ x ∈ Metric.closedBall (c₁ idx) (2 * ρ₁ idx),
          e₁ idx (g x) + (discLocBump (c₁ idx) (hρ₁_pos idx) x) • P_lin (p, x) ∈ (e₁ idx).target := by
        intro x hx
        apply hηtgt_spec x hx
        have hb_le : |discLocBump (c₁ idx) (hρ₁_pos idx) x| ≤ 1 := by
          rw [abs_of_nonneg (discLocBump (c₁ idx) (hρ₁_pos idx)).nonneg]
          exact (discLocBump (c₁ idx) (hρ₁_pos idx)).le_one
        have hx_norm : ‖x‖ ≤ M_b := by
          have h1 : ‖x - c₁ idx‖ ≤ 2 * ρ₁ idx := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          have htri : ‖x‖ ≤ ‖x - c₁ idx‖ + ‖c₁ idx‖ := by
            have := norm_add_le (x - c₁ idx) (c₁ idx); simpa using this
          dsimp [M_b]; linarith
        have hx0 : |x 0| ≤ M_b := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans hx_norm
        have hx1 : |x 1| ≤ M_b := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans hx_norm
        have hP_le : ‖P_lin (p, x)‖ < η_tgt := by
          have hv0_lt : ‖v₀‖ < η_tgt / (4 * M_b) := lt_of_lt_of_le hv₀ ((min_le_right _ _).trans (min_le_right _ _))
          have hv1_lt : ‖v₁‖ < η_tgt / (4 * M_b) := lt_of_lt_of_le hv₁ ((min_le_right _ _).trans (min_le_right _ _))
          calc ‖(x 0) • v₀ + (x 1) • v₁‖
              ≤ ‖(x 0) • v₀‖ + ‖(x 1) • v₁‖ := norm_add_le _ _
            _ = |x 0| * ‖v₀‖ + |x 1| * ‖v₁‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ M_b * ‖v₀‖ + M_b * ‖v₁‖ := add_le_add (mul_le_mul_of_nonneg_right hx0 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hx1 (norm_nonneg _))
            _ < M_b * (η_tgt / (4 * M_b)) + M_b * (η_tgt / (4 * M_b)) :=
                add_lt_add (mul_lt_mul_of_pos_left hv0_lt hMb_pos) (mul_lt_mul_of_pos_left hv1_lt hMb_pos)
            _ = η_tgt / 2 := by field_simp [hMb_pos.ne']; ring
            _ < η_tgt := by linarith
        calc ‖(discLocBump (c₁ idx) (hρ₁_pos idx) x) • P_lin (p, x)‖
            = |discLocBump (c₁ idx) (hρ₁_pos idx) x| * ‖P_lin (p, x)‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ‖P_lin (p, x)‖ := mul_le_mul_of_nonneg_right hb_le (norm_nonneg _)
          _ < η_tgt := by linarith
      let g_next := chartLocPert (e₁ idx) (Metric.ball (c₁ idx) (2 * ρ₁ idx)) g
        (discLocBump (c₁ idx) (hρ₁_pos idx)) (fun z => P_lin (p, z))
      have hP_sm_p : ContDiff ℝ ∞ (fun z => P_lin (p, z)) := hPlin_sm.comp (contDiff_const.prodMk contDiff_id)
      obtain ⟨hgn_sm, _, _, hgn_core⟩ :=
        chartLocPert_smooth hU hg_sm (he₁_max idx) (hρ₁_pos idx) (hcb₁_U idx) (hg_src idx) hP_sm_p hp_tgt
      refine ⟨g_next, hgn_sm, ?_, ?_, ?_⟩
      · intro x hx
        have h1 := hηc0_spec p (lt_of_lt_of_le hp_norm ((min_le_left _ _).trans (min_le_left _ _))) x hx
        have h2 := hg_cl x hx
        calc dist (g_next x) (f x) ≤ dist (g_next x) (g x) + dist (g x) (f x) := dist_triangle _ _ _
          _ < ε_eff / (2 * ((m : ℝ) + 1)) + ((k : ℝ) * (ε_eff / (2 * ((m : ℝ) + 1))) + ε_eff / (4 * ((m : ℝ) + 1))) :=
              add_lt_add h1 h2
          _ = ((k + 1 : ℕ) : ℝ) * (ε_eff / (2 * ((m : ℝ) + 1))) + ε_eff / (4 * ((m : ℝ) + 1)) := by
              push_cast; ring
      · intro j
        have hle : η_all_src ≤ η_src j := Finset.inf'_le η_src (Finset.mem_univ j)
        exact hηsrc_spec j p (lt_of_lt_of_le hp_norm ((min_le_right _ _).trans ((min_le_left _ _).trans hle)))
      · intro j hj x hxj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hηimm_spec p (lt_of_lt_of_le hp_norm ((min_le_left _ _).trans (min_le_right _ _))) hp_tgt x
            (mem_iUnion₂.mpr ⟨j, hlt, hxj⟩)
        · have hjidx : j = idx := Fin.ext heq
          subst hjidx
          have hx_in : x ∈ Metric.ball (c₁ idx) (5 * ρ₁ idx / 4) :=
            Metric.closedBall_subset_ball (by linarith [hρ₁_pos idx]) hxj
          have hcore_x := hgn_core x (Metric.ball_subset_closedBall hx_in)
          rw [isManifoldImmersionAt_iff_chart
            (hgn_sm.contMDiffAt (hU.mem_nhds (hcb₁_U idx (Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos idx]) hxj))))
            (he₁_max idx) hcore_x.1]
          have hev : (e₁ idx ∘ g_next) =ᶠ[𝓝 x] linPert24 (e₁ idx ∘ g) v₀ v₁ := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hx_in] with z hz
            have hz_eq := (hgn_core z (Metric.ball_subset_closedBall hz)).2
            simpa [Function.comp_apply, linPert24, P_lin, p, add_assoc] using hz_eq
          rw [hev.fderiv_eq]
          exact hlin_imm x hx_in
  obtain ⟨f_imm, hfimm_sm, hfimm_cl, _, hfimm_imm_K₁⟩ := hind_imm m le_rfl
  have hfimm_imm_U₁ : ∀ x ∈ U₁, IsManifoldImmersionAt 2 4 f_imm x := fun x hx => by
    rcases mem_iUnion.mp hx with ⟨i, hxi⟩
    exact hfimm_imm_K₁ i i.2 x (Metric.ball_subset_closedBall hxi)
  have hfimm_imm_K₁' : ∀ x ∈ K₁, IsManifoldImmersionAt 2 4 f_imm x := fun x hx => by
    rcases mem_iUnion.mp hx with ⟨i, hxi⟩
    exact hfimm_imm_K₁ i i.2 x hxi
  have hfimm_half : ∀ x ∈ K₀, dist (f_imm x) (f x) < 3 * ε_eff / 4 := fun x hx => by
    have h1 := hfimm_cl x hx
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfrac : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1).mpr (by linarith)
    have h2 : (m : ℝ) * (ε_eff / (2 * ((m : ℝ) + 1))) ≤ ε_eff / 2 := by
      have : (m : ℝ) * (ε_eff / (2 * ((m : ℝ) + 1))) = ((m : ℝ) / ((m : ℝ) + 1)) * (ε_eff / 2) := by
        field_simp [hm1.ne']
      rw [this]; nlinarith
    have h3 : ε_eff / (4 * ((m : ℝ) + 1)) ≤ ε_eff / 4 := by
      apply div_le_div_of_nonneg_left hεeff_pos.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  -- Step 2: Obtain uniform local-injectivity radius `λ > 0` for `f_imm` on compact `K₀`!
  have hloc_ex : ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ K₀, ∀ y ∈ K₀, dist x y ≤ 3 * lam → f_imm x = f_imm y → x = y := by
    have hpt : ∀ a : Euc 2, ∃ r : ℝ, 0 < r ∧ (a ∈ K₀ →
        ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r, f_imm x = f_imm y → x = y) := by
      intro a
      by_cases ha : a ∈ K₀
      · let ea := chartAt Euc4 (f_imm a)
        have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
          IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f_imm a)
        have ha_src : f_imm a ∈ ea.source := mem_chart_source Euc4 (f_imm a)
        have hopen : IsOpen (U ∩ f_imm ⁻¹' ea.source) :=
          hfimm_sm.continuousOn.isOpen_inter_preimage hU ea.open_source
        obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hopen a ⟨hK₀U ha, ha_src⟩
        have heaf_cd : ContDiffOn ℝ ∞ (ea ∘ f_imm) (Metric.ball a r0) :=
          contMDiffOn_iff_contDiffOn.mp
            ((contMDiffOn_of_mem_maximalAtlas hea).comp
              (hfimm_sm.mono (fun z hz => (hr0_sub hz).1)) (fun z hz => (hr0_sub hz).2))
        let L : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (ea ∘ f_imm) a
        have hL_inj : Function.Injective L := hfimm_imm_U₁ a (hK₀_U₁ ha)
        have hS_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty := ⟨mn_e0, by simp [mn_e0, PiLp.norm_single]⟩
        obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_isMinOn hS_ne
          (continuous_norm.comp L.continuous).continuousOn
        have hm_pos : 0 < ‖L u₀‖ := by
          refine norm_pos_iff.mpr fun h0 => ?_
          have hu0 : u₀ = 0 := (injective_iff_map_eq_zero _).mp hL_inj u₀ h0
          have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S
          rw [hu0, norm_zero] at h1; norm_num at h1
        have hL_lb : ∀ u : Euc 2, ‖L u₀‖ * ‖u‖ ≤ ‖L u‖ := fun u => by
          by_cases hu : u = 0
          · subst hu; simp
          · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
            have hunit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Euc 2) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
                inv_mul_cancel₀ hpos.ne']
            have h1 : ‖L u₀‖ ≤ ‖L (‖u‖⁻¹ • u)‖ := hu₀_min hunit
            rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div,
              le_div_iff₀ hpos] at h1
            exact h1
        have hfd_cont : ContinuousOn (fderiv ℝ (ea ∘ f_imm)) (Metric.ball a r0) :=
          (heaf_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn
        have hopen_fd : IsOpen {z ∈ Metric.ball a r0 | ‖fderiv ℝ (ea ∘ f_imm) z - L‖ < ‖L u₀‖ / 2} :=
          (continuous_norm.comp_continuousOn (hfd_cont.sub continuousOn_const)).isOpen_inter_preimage
            Metric.isOpen_ball (isOpen_lt continuous_id continuous_const)
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_fd a
          ⟨Metric.mem_ball_self hr0_pos, by rw [sub_self, norm_zero]; positivity⟩
        refine ⟨r, hr_pos, fun _ x hx y hy hEq => ?_⟩
        let H_a : Euc 2 → Euc4 := fun z => ea (f_imm z) - L z
        have hHa_diff : ∀ z ∈ Metric.ball a r, DifferentiableAt ℝ H_a z := fun z hz =>
          ((heaf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hr_sub hz).1)).differentiableAt (by simp)).sub L.differentiableAt
        have hHa_bd : ∀ z ∈ Metric.ball a r, ‖fderiv ℝ H_a z‖ ≤ ‖L u₀‖ / 2 := fun z hz => by
          have hcd_z := heaf_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hr_sub hz).1)
          have hfd_Ha : fderiv ℝ H_a z = fderiv ℝ (ea ∘ f_imm) z - L :=
            ((hcd_z.differentiableAt (by simp)).hasFDerivAt.sub L.hasFDerivAt).fderiv
          rw [hfd_Ha]; exact (hr_sub hz).2.le
        have hmvt := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le hHa_diff hHa_bd hy hx
        have hsub : H_a x - H_a y = -(L (x - y)) := by dsimp only [H_a]; rw [hEq, map_sub]; abel
        rw [hsub, norm_neg] at hmvt
        have hlb := hL_lb (x - y)
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))
      · exact ⟨1, zero_lt_one, fun h => False.elim (ha h)⟩
    choose r hr_pos hr_spec using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK₀.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (half_pos (hr_pos a))⟩)
    by_cases hs_ne : s.Nonempty
    · let sFin := hs_fin.toFinset
      have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
      let lam : ℝ := (sFin.inf' hsFin_ne r) / 8
      refine ⟨lam, by have := (Finset.lt_inf'_iff hsFin_ne).mpr fun a _ => hr_pos a; positivity, fun x hx y hy hxy hEq => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
      have hlam_le : 3 * lam ≤ r a / 2 := by
        have hinf : sFin.inf' hsFin_ne r ≤ r a := Finset.inf'_le r (hs_fin.mem_toFinset.mpr has)
        dsimp only [lam]; linarith [hr_pos a]
      have hx_in : x ∈ Metric.ball a (r a) := Metric.ball_subset_ball (by linarith [hr_pos a]) hxa
      have hy_in : y ∈ Metric.ball a (r a) := by
        rw [Metric.mem_ball] at hxa ⊢
        calc dist y a ≤ dist y x + dist x a := dist_triangle _ _ _
          _ = dist x y + dist x a := by rw [dist_comm y x]
          _ < r a / 2 + r a / 2 := by linarith
          _ = r a := add_halves _
      exact hr_spec a (hs_sub has) x hx_in y hy_in hEq
    · refine ⟨1, zero_lt_one, fun x hx _ _ _ _ => False.elim ?_⟩
      rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, _⟩
      exact hs_ne ⟨a, has⟩
  obtain ⟨lam, hlam_pos, hloc_fimm⟩ := hloc_ex
  -- Step 3: Cover `K₀` by small balls `D_a = closedBall (c₂ a) (ρ₂ a)` (`ρ₂ a ≤ lam / 2`) inside charts `e₂ a`!
  have hcov2_pt : ∀ x : Euc 2, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ lam / 2 ∧ (x ∈ K₀ →
      Metric.closedBall x (2 * ρ) ⊆ U₁ ∧
      f_imm '' Metric.closedBall x (2 * ρ) ⊆ (chartAt Euc4 (f_imm x)).source) := by
    intro x
    by_cases hx : x ∈ K₀
    · let ex := chartAt Euc4 (f_imm x)
      have hopen : IsOpen (U₁ ∩ f_imm ⁻¹' ex.source) :=
        (hfimm_sm.continuousOn.mono (hU₁_K₁.trans hK₁_U)).isOpen_inter_preimage hU₁_open ex.open_source
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x ⟨hK₀_U₁ hx, mem_chart_source Euc4 (f_imm x)⟩
      let ρ := min (r / 3) (lam / 2)
      refine ⟨ρ, lt_min (by positivity) (by positivity), min_le_right _ _, fun _ => ?_⟩
      have h2ρ_lt : 2 * ρ < r := by have := min_le_left (r / 3) (lam / 2); dsimp [ρ]; linarith
      refine ⟨fun z hz => (hr_sub (Metric.closedBall_subset_ball h2ρ_lt hz)).1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hr_sub (Metric.closedBall_subset_ball h2ρ_lt hz)).2
    · exact ⟨lam / 2, half_pos hlam_pos, le_rfl, fun h => False.elim (hx h)⟩
  choose ρ₂_pt hρ₂pt_pos hρ₂pt_le hρ₂pt_spec using hcov2_pt
  obtain ⟨s₂, hs₂_sub, hs₂_fin, hs₂_cov⟩ := hK₀.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hρ₂pt_pos x)⟩)
  let s₂List := hs₂_fin.toFinset.toList
  let L : ℕ := s₂List.length
  let c₂ (a : Fin L) : Euc 2 := s₂List.get a
  have hc₂_mem : ∀ a : Fin L, c₂ a ∈ K₀ := fun a =>
    hs₂_sub (hs₂_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem _ a)))
  let ρ₂ (a : Fin L) : ℝ := ρ₂_pt (c₂ a)
  have hρ₂_pos : ∀ a : Fin L, 0 < ρ₂ a := fun a => hρ₂pt_pos (c₂ a)
  have hρ₂_le : ∀ a : Fin L, ρ₂ a ≤ lam / 2 := fun a => hρ₂pt_le (c₂ a)
  let e₂ (a : Fin L) : OpenPartialHomeomorph M Euc4 := chartAt Euc4 (f_imm (c₂ a))
  have he₂_max : ∀ a : Fin L, e₂ a ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := fun a =>
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f_imm (c₂ a))
  have hcb₂_U₁ : ∀ a : Fin L, Metric.closedBall (c₂ a) (2 * ρ₂ a) ⊆ U₁ := fun a =>
    (hρ₂pt_spec (c₂ a) (hc₂_mem a)).1
  have hcb₂_U : ∀ a : Fin L, Metric.closedBall (c₂ a) (2 * ρ₂ a) ⊆ U := fun a =>
    (hcb₂_U₁ a).trans (hU₁_K₁.trans hK₁_U)
  have hcb₂_src0 : ∀ a : Fin L, f_imm '' Metric.closedBall (c₂ a) (2 * ρ₂ a) ⊆ (e₂ a).source := fun a =>
    (hρ₂pt_spec (c₂ a) (hc₂_mem a)).2
  let D₂ (a : Fin L) : Set (Euc 2) := Metric.closedBall (c₂ a) (ρ₂ a)
  have hK₀_cov_D₂ : ∀ x ∈ K₀, ∃ a : Fin L, x ∈ D₂ a := fun x hx => by
    rcases mem_iUnion₂.mp (hs₂_cov hx) with ⟨c, hcs, hxc⟩
    have hmem : c ∈ s₂List := Finset.mem_toList.mpr (hs₂_fin.mem_toFinset.mpr hcs)
    rcases List.mem_iff_get.mp hmem with ⟨a, rfl⟩
    exact ⟨a, Metric.ball_subset_closedBall hxc⟩
  have hD₂_sub_U : ∀ a : Fin L, D₂ a ⊆ U := fun a =>
    (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos a])).trans (hcb₂_U a)
  -- Step 4: Finite induction `k = 0..L` making `D₂ a` transverse to EVERY `D₂ b` with `2 * lam ≤ dist (c₂ a) (c₂ b)`!
  have hind_tr : ∀ k ≤ L, ∃ g : Euc 2 → M,
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U ∧
      (∀ x ∈ K₀, dist (g x) (f_imm x) < (k : ℝ) * (ε_eff / (8 * ((L : ℝ) + 1))) + ε_eff / (16 * ((L : ℝ) + 1))) ∧
      (∀ a : Fin L, g '' Metric.closedBall (c₂ a) (2 * ρ₂ a) ⊆ (e₂ a).source) ∧
      (∀ x ∈ K₁, IsManifoldImmersionAt 2 4 g x) ∧
      (∀ x ∈ K₀, ∀ y ∈ K₀, dist x y ≤ 3 * lam → g x = g y → x = y) ∧
      (∀ a : Fin L, a.1 < k → ∀ b : Fin L, 2 * lam ≤ dist (c₂ a) (c₂ b) →
        ∀ x ∈ D₂ a, ∀ y ∈ D₂ b, IsManifoldTransverseAt 4 g g x y) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨f_imm, hfimm_sm, fun x _ => by rw [dist_self]; positivity, hcb₂_src0, hfimm_imm_K₁',
        hloc_fimm, fun a ha => by omega⟩
    | succ k ih =>
      obtain ⟨g, hg_sm, hg_cl, hg_src, hg_immK₁, hg_loc, hg_tr⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin L := ⟨k, hk⟩
      let P_tr : Euc4 × Euc 2 → Euc4 := fun q => q.1
      have hPtr_sm : ContDiff ℝ ∞ P_tr := contDiff_fst
      have hPtr0 : ∀ x, P_tr (0, x) = 0 := fun _ => rfl
      -- Collect all margins!
      obtain ⟨η_tgt, hηtgt_pos, hηtgt_spec⟩ :=
        exists_chart_target_margin (hg_sm.continuousOn.mono (hcb₂_U idx)) (hg_src idx)
      obtain ⟨η_c0, hηc0_pos, hηc0_spec⟩ :=
        exists_chartLocPert_c0_margin hU hK₀ hK₀U hg_sm (he₂_max idx) (hρ₂_pos idx) (hcb₂_U idx) (hg_src idx)
          hPtr_sm hPtr0 (by positivity : 0 < ε_eff / (8 * ((L : ℝ) + 1)))
      have hK₁_cpt : IsCompact K₁ := isCompact_iUnion fun _ => isCompact_closedBall _ _
      obtain ⟨η_imm, hηimm_pos, hηimm_spec⟩ :=
        exists_chartLocPert_immersion_margin hU hK₁_cpt hK₁_U hg_sm hg_immK₁
          (he₂_max idx) (hρ₂_pos idx) (hcb₂_U idx) (hg_src idx) hPtr_sm hPtr0
      obtain ⟨η_loc, hηloc_pos, hηloc_spec⟩ :=
        exists_chartLocPert_local_inj_margin hU hK₀ hK₀U hg_sm (fun x hx => hg_immK₁ x (hU₁_K₁ (hK₀_U₁ hx)))
          hg_loc (he₂_max idx) (hρ₂_pos idx) (hcb₂_U idx) (hg_src idx) hPtr_sm hPtr0
      -- Preserve `g_next '' closedBall (c₂ a) (2 * ρ₂ a) ⊆ (e₂ a).source` for all `a : Fin L`!
      have hkeep_src : ∀ a : Fin L, ∃ η_a : ℝ, 0 < η_a ∧ ∀ v : Euc4, ‖v‖ < η_a →
          (chartLocPert (e₂ idx) (Metric.ball (c₂ idx) (2 * ρ₂ idx)) g (discLocBump (c₂ idx) (hρ₂_pos idx))
            (fun _ => v)) '' Metric.closedBall (c₂ a) (2 * ρ₂ a) ⊆ (e₂ a).source := by
        intro a
        have hKa_cpt : IsCompact (g '' Metric.closedBall (c₂ a) (2 * ρ₂ a)) :=
          (isCompact_closedBall _ _).image_of_continuousOn (hg_sm.continuousOn.mono (hcb₂_U a))
        have hεa_ex : ∃ εa : ℝ, 0 < εa ∧ ∀ x ∈ Metric.closedBall (c₂ a) (2 * ρ₂ a),
            Metric.ball (g x) εa ⊆ (e₂ a).source := by
          have hpt : ∀ y : M, ∃ r : ℝ, 0 < r ∧ (y ∈ g '' Metric.closedBall (c₂ a) (2 * ρ₂ a) →
              Metric.ball y (2 * r) ⊆ (e₂ a).source) := by
            intro y
            by_cases hy : y ∈ g '' Metric.closedBall (c₂ a) (2 * ρ₂ a)
            · obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (e₂ a).open_source y (hg_src a hy)
              exact ⟨r / 2, half_pos hr, fun _ => by simpa [mul_div_cancel₀] using hrsub⟩
            · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
          choose rad hrad_pos hrad_sub using hpt
          obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hKa_cpt.elim_finite_subcover_image
            (fun _ _ => Metric.isOpen_ball) (fun y hy => mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hrad_pos y)⟩)
          have ht_ne : t.Nonempty := by
            rcases mem_iUnion₂.mp (ht_cov ⟨c₂ a, Metric.mem_closedBall_self (by linarith [hρ₂_pos a]), rfl⟩) with ⟨y, hy, _⟩
            exact ⟨y, hy⟩
          let tFin := ht_fin.toFinset
          have htFin_ne : tFin.Nonempty := by rcases ht_ne with ⟨y, hy⟩; exact ⟨y, ht_fin.mem_toFinset.mpr hy⟩
          let εa := tFin.inf' htFin_ne rad
          refine ⟨εa, (Finset.lt_inf'_iff htFin_ne).mpr fun y _ => hrad_pos y, fun x hx w hw => ?_⟩
          rcases mem_iUnion₂.mp (ht_cov ⟨x, hx, rfl⟩) with ⟨v, hvt, hxv⟩
          have hεv : εa ≤ rad v := Finset.inf'_le rad (ht_fin.mem_toFinset.mpr hvt)
          apply hrad_sub v (ht_sub hvt)
          rw [Metric.mem_ball] at hw hxv ⊢
          calc dist w v ≤ dist w (g x) + dist (g x) v := dist_triangle _ _ _
            _ < εa + rad v := add_lt_add hw hxv
            _ ≤ 2 * rad v := by linarith
        obtain ⟨εa, hεa_pos, hεa_sub⟩ := hεa_ex
        obtain ⟨ηa, hηa_pos, hηa_spec⟩ :=
          exists_chartLocPert_c0_margin hU (isCompact_closedBall (c₂ a) (2 * ρ₂ a)) (hcb₂_U a)
            hg_sm (he₂_max idx) (hρ₂_pos idx) (hcb₂_U idx) (hg_src idx) hPtr_sm hPtr0 hεa_pos
        refine ⟨ηa, hηa_pos, fun v hv => ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        exact hεa_sub x hx (hηa_spec v hv x hx)
      choose η_src hηsrc_pos hηsrc_spec using hkeep_src
      let η_all_src : ℝ := (Finset.univ : Finset (Fin L)).inf' ⟨idx, Finset.mem_univ idx⟩ η_src
      have hηallsrc_pos : 0 < η_all_src := (Finset.lt_inf'_iff _).mpr fun a _ => hηsrc_pos a
      -- Preserve transversality on ALL previously-processed far pairs `(a, b)` (`a.1 < k`, `2 * lam ≤ dist (c₂ a) (c₂ b)`)!
      have hkeep_tr : ∀ ab : Fin L × Fin L, ∃ η_ab : ℝ, 0 < η_ab ∧
          (ab.1.1 < k → 2 * lam ≤ dist (c₂ ab.1) (c₂ ab.2) → ∀ v : Euc4, ‖v‖ < η_ab →
            (∀ x ∈ Metric.closedBall (c₂ idx) (2 * ρ₂ idx),
              e₂ idx (g x) + (discLocBump (c₂ idx) (hρ₂_pos idx) x) • v ∈ (e₂ idx).target) →
            ∀ x ∈ D₂ ab.1, ∀ y ∈ D₂ ab.2,
              IsManifoldTransverseAt 4
                (chartLocPert (e₂ idx) (Metric.ball (c₂ idx) (2 * ρ₂ idx)) g (discLocBump (c₂ idx) (hρ₂_pos idx)) (fun _ => v))
                (chartLocPert (e₂ idx) (Metric.ball (c₂ idx) (2 * ρ₂ idx)) g (discLocBump (c₂ idx) (hρ₂_pos idx)) (fun _ => v))
                x y) := by
        rintro ⟨a, b⟩
        by_cases hcond : a.1 < k ∧ 2 * lam ≤ dist (c₂ a) (c₂ b)
        · obtain ⟨ηab, hηab_pos, hηab_spec⟩ :=
            exists_chartLocPert_transverse_margin hU (isCompact_closedBall _ _) (isCompact_closedBall _ _)
              (hD₂_sub_U a) (hD₂_sub_U b) hg_sm (hg_tr a hcond.1 b hcond.2)
              (he₂_max idx) (hρ₂_pos idx) (hcb₂_U idx) (hg_src idx) hPtr_sm hPtr0
          exact ⟨ηab, hηab_pos, fun _ _ => hηab_spec⟩
        · exact ⟨1, zero_lt_one, fun h1 h2 => False.elim (hcond ⟨h1, h2⟩)⟩
      choose η_tr hηtr_pos hηtr_spec using hkeep_tr
      let η_all_tr : ℝ := (Finset.univ : Finset (Fin L × Fin L)).inf' ⟨(idx, idx), Finset.mem_univ _⟩ η_tr
      have hηalltr_pos : 0 < η_all_tr := (Finset.lt_inf'_iff _).mpr fun ab _ => hηtr_pos ab
      let η_step : ℝ := min (min (min η_c0 η_imm) (min η_loc η_tgt)) (min η_all_src η_all_tr)
      have hηstep_pos : 0 < η_step :=
        lt_min (lt_min (lt_min hηc0_pos hηimm_pos) (lt_min hηloc_pos hηtgt_pos)) (lt_min hηallsrc_pos hηalltr_pos)
      -- Apply Sard translation transversality between `e₂ idx ∘ g` on `ball (c₂ idx) (5 * ρ₂ idx / 4)`
      -- and `e₂ idx ∘ g` on `U ∩ g⁻¹ (e₂ idx).source`!
      let V_idx : Set (Euc 2) := Metric.ball (c₂ idx) (5 * ρ₂ idx / 4)
      let W_idx : Set (Euc 2) := U ∩ g ⁻¹' (e₂ idx).source
      have hWidx_open : IsOpen W_idx := hg_sm.continuousOn.isOpen_inter_preimage hU (e₂ idx).open_source
      have hV_cd : ContDiffOn ℝ ∞ (e₂ idx ∘ g) V_idx :=
        contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (he₂_max idx)).comp
            (hg_sm.mono ((Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos idx]))).trans (hcb₂_U idx)))
            (fun z hz => hg_src idx ⟨z, Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by linarith [hρ₂_pos idx]) hz), rfl⟩))
      have hW_cd : ContDiffOn ℝ ∞ (e₂ idx ∘ g) W_idx :=
        contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (he₂_max idx)).comp (hg_sm.mono Set.inter_subset_left) Set.inter_subset_right)
      obtain ⟨v, hv_norm, hv_tr⟩ := exists_small_translation_transverse_fin (rfl : 2 + 2 = 4) (A := 1) (B := 1)
        (U₁ := fun _ => V_idx) (U₂ := fun _ => W_idx)
        (f₁ := fun _ => e₂ idx ∘ g) (f₂ := fun _ => e₂ idx ∘ g)
        (fun _ => Metric.isOpen_ball) (fun _ => hWidx_open)
        (fun _ => hV_cd.differentiableOn (by simp)) (fun _ => hW_cd.differentiableOn (by simp))
        hηstep_pos
      have hv_tgt : ∀ x ∈ Metric.closedBall (c₂ idx) (2 * ρ₂ idx),
          e₂ idx (g x) + (discLocBump (c₂ idx) (hρ₂_pos idx) x) • v ∈ (e₂ idx).target := by
        intro x hx
        apply hηtgt_spec x hx
        have hb_le : |discLocBump (c₂ idx) (hρ₂_pos idx) x| ≤ 1 := by
          rw [abs_of_nonneg (discLocBump (c₂ idx) (hρ₂_pos idx)).nonneg]
          exact (discLocBump (c₂ idx) (hρ₂_pos idx)).le_one
        have hv_lt : ‖v‖ < η_tgt := lt_of_lt_of_le hv_norm (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
        calc ‖(discLocBump (c₂ idx) (hρ₂_pos idx) x) • v‖
            = |discLocBump (c₂ idx) (hρ₂_pos idx) x| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hb_le (norm_nonneg _)
          _ < η_tgt := by linarith
      let g_next := chartLocPert (e₂ idx) (Metric.ball (c₂ idx) (2 * ρ₂ idx)) g
        (discLocBump (c₂ idx) (hρ₂_pos idx)) (fun _ => v)
      obtain ⟨hgn_sm, hgn_out, _, hgn_core⟩ :=
        chartLocPert_smooth hU hg_sm (he₂_max idx) (hρ₂_pos idx) (hcb₂_U idx) (hg_src idx) contDiff_const hv_tgt
      refine ⟨g_next, hgn_sm, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have h1 := hηc0_spec v (lt_of_lt_of_le hv_norm (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))) x hx
        have h2 := hg_cl x hx
        calc dist (g_next x) (f_imm x) ≤ dist (g_next x) (g x) + dist (g x) (f_imm x) := dist_triangle _ _ _
          _ < ε_eff / (8 * ((L : ℝ) + 1)) + ((k : ℝ) * (ε_eff / (8 * ((L : ℝ) + 1))) + ε_eff / (16 * ((L : ℝ) + 1))) :=
              add_lt_add h1 h2
          _ = ((k + 1 : ℕ) : ℝ) * (ε_eff / (8 * ((L : ℝ) + 1))) + ε_eff / (16 * ((L : ℝ) + 1)) := by
              push_cast; ring
      · intro a
        have hle : η_all_src ≤ η_src a := Finset.inf'_le η_src (Finset.mem_univ a)
        exact hηsrc_spec a v (lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_left _ _).trans hle)))
      · exact hηimm_spec v (lt_of_lt_of_le hv_norm (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))) hv_tgt
      · exact hηloc_spec v (lt_of_lt_of_le hv_norm (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
      · intro a ha b hdist x hxD y hyD
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · have hle : η_all_tr ≤ η_tr (a, b) := Finset.inf'_le η_tr (Finset.mem_univ (a, b))
          exact hηtr_spec (a, b) hlt hdist v
            (lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_right _ _).trans hle))) hv_tgt x hxD y hyD
        · have haidx : a = idx := Fin.ext heq
          subst haidx
          -- New piece `a = idx` vs `b` (`2 * lam ≤ dist (c₂ idx) (c₂ b)`):
          -- `y ∈ D₂ b` lies strictly outside `closedBall (c₂ idx) (7 * ρ₂ idx / 4)` so `g_next =ᶠ[𝓝 y] g`!
          have hy_out : y ∉ Metric.closedBall (c₂ idx) (7 * ρ₂ idx / 4) := by
            intro hmem
            have h1 : dist y (c₂ idx) ≤ 7 * ρ₂ idx / 4 := Metric.mem_closedBall.mp hmem
            have h2 : dist y (c₂ b) ≤ ρ₂ b := Metric.mem_closedBall.mp hyD
            have htri : dist (c₂ idx) (c₂ b) ≤ dist (c₂ idx) y + dist y (c₂ b) := dist_triangle _ _ _
            rw [dist_comm (c₂ idx) y] at htri
            linarith [hρ₂_le idx, hρ₂_le b]
          have hgn_y : g_next y = g y := hgn_out y hy_out
          intro hEq
          have hx_V : x ∈ V_idx := Metric.closedBall_subset_ball (by linarith [hρ₂_pos idx]) hxD
          have hgx_src : g_next x ∈ (e₂ idx).source := (hgn_core x (Metric.ball_subset_closedBall hx_V)).1
          have hgy_src : g y ∈ (e₂ idx).source := by rw [← hgn_y, ← hEq]; exact hgx_src
          have hy_W : y ∈ W_idx := ⟨hD₂_sub_U b hyD, hgy_src⟩
          have hev_x : (e₂ idx ∘ g_next) =ᶠ[𝓝 x] fun z => (e₂ idx ∘ g) z + v := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hx_V] with z hz
            exact (hgn_core z (Metric.ball_subset_closedBall hz)).2
          have hev_y : (e₂ idx ∘ g_next) =ᶠ[𝓝 y] (e₂ idx ∘ g) := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy_out] with z hz
            exact congrArg (e₂ idx) (hgn_out z hz)
          have htr_e : IsTransverseAt (e₂ idx ∘ g_next) (e₂ idx ∘ g_next) x y := by
            intro hEq_e
            have hEq_v : (e₂ idx ∘ g) x + v = (e₂ idx ∘ g) y := by
              have hx_eq : (e₂ idx ∘ g_next) x = (e₂ idx ∘ g) x + v := hev_x.self_of_nhds
              have hy_eq : (e₂ idx ∘ g_next) y = (e₂ idx ∘ g) y := hev_y.self_of_nhds
              exact hx_eq.symm.trans (hEq_e.trans hy_eq)
            have hspan := hv_tr 0 0 x hx_V y hy_W hEq_v
            rwa [hev_x.fderiv_eq, hev_y.fderiv_eq]
          have hgny_src : g_next y ∈ (e₂ idx).source := by rw [hgn_y]; exact hgy_src
          exact ((isManifoldTransverseAt_iff_chart
            (hgn_sm.contMDiffAt (hU.mem_nhds (hD₂_sub_U idx hxD)))
            (hgn_sm.contMDiffAt (hU.mem_nhds (hD₂_sub_U b hyD)))
            (he₂_max idx) hgx_src hgny_src).mpr htr_e) hEq
  obtain ⟨g, hg_sm, hg_cl_fimm, _, hg_immK₁, hg_loc, hg_tr_far⟩ := hind_tr L le_rfl
  -- Verify ALL final conclusions!
  have hg_close_eff : ∀ x ∈ K₀, dist (g x) (f x) < ε_eff := fun x hx => by
    have h1 := hg_cl_fimm x hx
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hfrac : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 := (div_le_one hL1).mpr (by linarith)
    have h2 : (L : ℝ) * (ε_eff / (8 * ((L : ℝ) + 1))) ≤ ε_eff / 8 := by
      have : (L : ℝ) * (ε_eff / (8 * ((L : ℝ) + 1))) = ((L : ℝ) / ((L : ℝ) + 1)) * (ε_eff / 8) := by
        field_simp [hL1.ne']
      rw [this]; nlinarith
    have h3 : ε_eff / (16 * ((L : ℝ) + 1)) ≤ ε_eff / 16 := by
      apply div_le_div_of_nonneg_left hεeff_pos.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) L])
    have h4 := hfimm_half x hx
    calc dist (g x) (f x) ≤ dist (g x) (f_imm x) + dist (f_imm x) (f x) := dist_triangle _ _ _
      _ < ε_eff := by linarith
  have hg_trans_all : ∀ x ∈ K₀, ∀ y ∈ K₀, x ≠ y → IsManifoldTransverseAt 4 g g x y := by
    intro x hx y hy hne
    obtain ⟨a, hxa⟩ := hK₀_cov_D₂ x hx
    obtain ⟨b, hyb⟩ := hK₀_cov_D₂ y hy
    by_cases hfar : 2 * lam ≤ dist (c₂ a) (c₂ b)
    · exact hg_tr_far a a.2 b hfar x hxa y hyb
    · push Not at hfar
      intro hEq
      exfalso
      have hxy_le : dist x y ≤ 3 * lam := by
        have h1 : dist x (c₂ a) ≤ lam / 2 := (Metric.mem_closedBall.mp hxa).trans (hρ₂_le a)
        have h2 : dist (c₂ b) y ≤ lam / 2 := by rw [dist_comm]; exact (Metric.mem_closedBall.mp hyb).trans (hρ₂_le b)
        calc dist x y ≤ dist x (c₂ b) + dist (c₂ b) y := dist_triangle _ _ _
          _ ≤ (dist x (c₂ a) + dist (c₂ a) (c₂ b)) + dist (c₂ b) y := add_le_add (dist_triangle _ _ _) le_rfl
          _ ≤ 3 * lam := by linarith
      exact hne (hg_loc x hx y hy hxy_le hEq)
  have hg_fin : {p : Euc 2 × Euc 2 | p.1 ∈ K₀ ∧ p.2 ∈ K₀ ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite := by
    let farPairs : Set (Fin L × Fin L) := {ab | 2 * lam ≤ dist (c₂ ab.1) (c₂ ab.2)}
    have hsub : {p : Euc 2 × Euc 2 | p.1 ∈ K₀ ∧ p.2 ∈ K₀ ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2} ⊆
        ⋃ ab ∈ farPairs, {p : Euc 2 × Euc 2 | p.1 ∈ D₂ ab.1 ∧ p.2 ∈ D₂ ab.2 ∧ g p.1 = g p.2} := by
      rintro ⟨x, y⟩ ⟨hx, hy, hne, hEq⟩
      obtain ⟨a, hxa⟩ := hK₀_cov_D₂ x hx
      obtain ⟨b, hyb⟩ := hK₀_cov_D₂ y hy
      have hfar : 2 * lam ≤ dist (c₂ a) (c₂ b) := by
        by_contra hlt; push Not at hlt
        have hxy_le : dist x y ≤ 3 * lam := by
          have h1 : dist x (c₂ a) ≤ lam / 2 := (Metric.mem_closedBall.mp hxa).trans (hρ₂_le a)
          have h2 : dist (c₂ b) y ≤ lam / 2 := by rw [dist_comm]; exact (Metric.mem_closedBall.mp hyb).trans (hρ₂_le b)
          calc dist x y ≤ dist x (c₂ b) + dist (c₂ b) y := dist_triangle _ _ _
            _ ≤ (dist x (c₂ a) + dist (c₂ a) (c₂ b)) + dist (c₂ b) y := add_le_add (dist_triangle _ _ _) le_rfl
            _ ≤ 3 * lam := by linarith
        exact hne (hg_loc x hx y hy hxy_le hEq)
      exact mem_iUnion₂.mpr ⟨(a, b), hfar, hxa, hyb, hEq⟩
    refine ((Set.toFinite farPairs).biUnion fun ab hab => ?_).subset hsub
    exact finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
      (isCompact_closedBall _ _) hU (hD₂_sub_U ab.1) hg_sm
      (isCompact_closedBall _ _) hU (hD₂_sub_U ab.2) hg_sm
      (hg_tr_far ab.1 ab.1.2 ab.2 hab)
  refine ⟨g, U₁, hU₁_open, hK₀_U₁, hU₁_K₁.trans hK₁_U, hg_sm,
    fun x hx => lt_of_lt_of_le (hg_close_eff x hx) (min_le_left _ _), ?_, ?_,
    fun x hx => hg_immK₁ x (hU₁_K₁ hx), hg_trans_all, hg_fin⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxK
    exact hεK_sub x hx (lt_of_lt_of_le (hg_close_eff x hx) ((min_le_right _ _).trans (min_le_right _ _))) hxK
  · exact hε_ctrl g fun x hx => lt_of_lt_of_le (hg_close_eff x hx) ((min_le_right _ _).trans (min_le_left _ _))

end ManifoldGenericImmersion

/-! ## Part 4 — Literal `SmoothTransverseChart` Wrapper, End-to-End Pipeline & Non-Vacuity Witness -/

section SmoothTransverseAndEndToEnd

/-- **Direct Literal `SmoothTransverseChart` Builder from `IsManifoldTransverseAt 4`**:
Turns ANY manifold-transverse intersection `g₁ x₁ = g₂ x₂ ∈ M \ K` of two `C^∞` surface maps
into a literal `Core.SmoothTransverseChart r δ K (g₁ '' U₁) (g₂ '' U₂) (g₁ x₁)`! -/
theorem exists_smoothTransverseChart_of_manifold_transverse
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) (δ : ControlRadius)
    {K : Set M} (hK : IsClosed K)
    {U₁ U₂ : Set (Euc 2)} {g₁ g₂ : Euc 2 → M}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hg₁ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₁ U₁)
    (hg₂ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₂ U₂)
    {x₁ x₂ : Euc 2} (hx₁ : x₁ ∈ U₁) (hx₂ : x₂ ∈ U₂)
    (hEq : g₁ x₁ = g₂ x₂) (hpK : g₁ x₁ ∉ K)
    (htrans : IsManifoldTransverseAt 4 g₁ g₂ x₁ x₂) :
    Nonempty (SmoothTransverseChart r δ K (g₁ '' U₁) (g₂ '' U₂) (g₁ x₁)) := by
  let e₀ := chartAt Euc4 (g₁ x₁)
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g₁ x₁)
  have hp_src : g₁ x₁ ∈ e₀.source := mem_chart_source Euc4 (g₁ x₁)
  have htr_e₀ : IsTransverseAt (e₀ ∘ g₁) (e₀ ∘ g₂) x₁ x₂ :=
    (isManifoldTransverseAt_iff_chart
      (hg₁.contMDiffAt (hU₁.mem_nhds hx₁)) (hg₂.contMDiffAt (hU₂.mem_nhds hx₂))
      he₀ hp_src (hEq ▸ hp_src)).mp htrans
  obtain ⟨T⟩ := exists_maxSmoothTransverseChart_of_manifold_transverse hr δ hK hU₁ hU₂ hg₁ hg₂
    hx₁ hx₂ hEq hpK he₀ hp_src htr_e₀
  exact ⟨T.toSmoothTransverseChart⟩

/-- **End-to-End Controlled Continuous Disc → Self-Transverse `C^∞` Immersion with `SmoothTransverseChart`s**:
Combines `Smooth4DApproximation.exists_smooth_disc_approx_controlled_4d` +
`exists_manifold_generic_immersion_2_4` + `exists_smoothTransverseChart_of_manifold_transverse`:
upgrades ANY continuous `< δ`-controlled disc `D : Euc 2 → M` in `M \ K` into a `C^∞` self-transverse
immersion `g` within `< ε` of `D`, avoiding `K`, preserving `HasControlDiameter r δ`, with FINITE
double points and a literal `SmoothTransverseChart` at EVERY double point! -/
theorem exists_controlled_generic_immersion_of_continuous_disc_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {K : Set M} (hK : IsClosed K)
    {D : Euc 2 → M} (hD : Continuous D)
    (hD_disjK : Disjoint (D '' Metric.closedBall (0 : Euc 2) 1) K)
    (hD_small : HasControlDiameter r δ (D '' Metric.closedBall (0 : Euc 2) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Euc 2 → M) (U₁ : Set (Euc 2)),
      IsOpen U₁ ∧ Metric.closedBall (0 : Euc 2) 1 ⊆ U₁ ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U₁ ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, dist (g x) (D x) < ε) ∧
      Disjoint (g '' Metric.closedBall (0 : Euc 2) 1) K ∧
      HasControlDiameter r δ (g '' Metric.closedBall (0 : Euc 2) 1) ∧
      (∀ x ∈ U₁, IsManifoldImmersionAt 2 4 g x) ∧
      {p : Euc 2 × Euc 2 | p.1 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        x ≠ y → g x = g y →
        Nonempty (SmoothTransverseChart r δ K (g '' U₁) (g '' U₁) (g x))) := by
  obtain ⟨D_sm, V, hV_open, hD2V, _, _, hDsm_diff, _, hDsm_disjK, hDsm_small, hDsm_close⟩ :=
    exists_smooth_disc_approx_controlled_4d hr hK hD hD_disjK hD_small
      isClosed_empty isOpen_empty Subset.rfl (fun _ h => False.elim h) (half_pos hε)
  obtain ⟨g, U₁, hU₁_open, hD2U₁, hU₁V, hg_sm, hg_close, hg_disjK, hg_small, hg_imm, hg_tr, hg_fin⟩ :=
    exists_manifold_generic_immersion_2_4 hr hK hV_open (isCompact_closedBall (0 : Euc 2) 1) hD2V
      hDsm_diff hDsm_disjK hDsm_small (half_pos hε)
  refine ⟨g, U₁, hU₁_open, hD2U₁, hg_sm.mono hU₁V, fun x hx => ?_, hg_disjK, hg_small, hg_imm, hg_fin,
    fun x hx y hy hne hEq => ?_⟩
  · calc dist (g x) (D x) ≤ dist (g x) (D_sm x) + dist (D_sm x) (D x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hg_close x hx) (hDsm_close x hx)
      _ = ε := add_halves ε
  · have hgxK : g x ∉ K := Set.disjoint_left.mp hg_disjK ⟨x, hx, rfl⟩
    exact exists_smoothTransverseChart_of_manifold_transverse hr δ hK hU₁_open hU₁_open
      (hg_sm.mono hU₁V) (hg_sm.mono hU₁V) (hD2U₁ hx) (hD2U₁ hy) hEq hgxK (hg_tr x hx y hy hne)

/-- **Concrete Non-Vacuity Witness**:
1. Turns the curved `C^∞` paraboloid immersion `(u, v) ↦ (u, v, u², v²)` in `ℝ⁴` into a genuine
   `CInfFramedDisc b` avoiding `{z | 10 ≤ ‖z‖}` via `exists_cinfFramedDisc_of_immersion_2_4`, AND
2. Perturbs the singular constant map `0 : Euc 2 → Euc4` into a self-transverse smooth immersion
   with finite double points and literal `SmoothTransverseChart`s! -/
theorem nonvacuity_manifold_normal_framing_and_generic_4d :
    let r0 : Euc4 → HalfLine := fun _ => ⟨0, le_rfl⟩
    let δ0 : ControlRadius := ⟨fun _ => 1, continuous_const, fun _ => zero_lt_one⟩
    let K0 : Set Euc4 := {z : Euc4 | 10 ≤ ‖z‖}
    let parab : Euc 2 → Euc4 := fun x => WithLp.toLp 2 ![x 0, x 1, x 0 ^ 2, x 1 ^ 2]
    (∃ (b : FramedDiskBoundary Euc4 K0) (D : CInfFramedDisc b),
      (∀ x : ClosedD2, D.core x = parab x.1) ∧
      HasControlDiameter r0 δ0 (Set.range D.framing)) ∧
    (∃ (g : Euc 2 → Euc4) (U₁ : Set (Euc 2)),
      IsOpen U₁ ∧ Metric.closedBall (0 : Euc 2) 1 ⊆ U₁ ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, ‖g x‖ < 1 / 10) ∧
      (∀ x ∈ U₁, IsManifoldImmersionAt 2 4 g x) ∧
      {p : Euc 2 × Euc 2 | p.1 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite) := by
  intro r0 δ0 K0 parab
  have hr0 : Continuous r0 := continuous_const
  have hK0 : IsClosed K0 := isClosed_le continuous_const continuous_norm
  constructor
  · have hparab_cd : ContDiff ℝ ∞ parab := by
      have hpi : ContDiff ℝ ∞ (fun x : Euc 2 => fun i : Fin 4 => ![x 0, x 1, x 0 ^ 2, x 1 ^ 2] i) := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
    have hparab_imm : ∀ x ∈ (Set.univ : Set (Euc 2)), IsManifoldImmersionAt 2 4 parab x := by
      intro x _
      change Function.Injective (fderiv ℝ (id ∘ parab) x)
      rw [Function.id_comp]
      have hproj : ∀ u : Euc 2, (projLeft (rfl : 2 + 2 = 4)) (fderiv ℝ parab x u) = u := by
        intro u
        have hcomp : HasFDerivAt ((projLeft (rfl : 2 + 2 = 4)) ∘ parab)
            ((projLeft (rfl : 2 + 2 = 4)).comp (fderiv ℝ parab x)) x :=
          (projLeft (rfl : 2 + 2 = 4)).hasFDerivAt.comp x (hparab_cd.differentiable (by simp) x).hasFDerivAt
        have hid : ((projLeft (rfl : 2 + 2 = 4)) ∘ parab) = id := by
          funext z; ext i; fin_cases i <;> rfl
        rw [hid] at hcomp
        have hEq := hcomp.unique (hasFDerivAt_id x)
        exact DFunLike.congr_fun hEq u
      intro u v huv
      rw [← hproj u, ← hproj v, huv]
    have hparab_disj : Disjoint (parab '' Metric.closedBall (0 : Euc 2) 1) K0 := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hxK
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      have h0 : |x 0| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans hx1
      have h1 : |x 1| ≤ 1 := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖).trans hx1
      have hsq : ‖parab x‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs]
        change x 0 ^ 2 + x 1 ^ 2 + (x 0 ^ 2) ^ 2 + (x 1 ^ 2) ^ 2 ≤ 4
        have hs0 : x 0 ^ 2 ≤ 1 := by nlinarith [abs_le.mp h0]
        have hs1 : x 1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
        nlinarith
      have hge : 10 ≤ ‖parab x‖ := hxK
      nlinarith
    have hparab_small : HasControlDiameter r0 δ0 (parab '' Metric.closedBall (0 : Euc 2) 1) := by
      intro _ _ _ _; change dist (⟨0, le_rfl⟩ : HalfLine) ⟨0, le_rfl⟩ < 1; simp
    have hparab_inj : Set.InjOn parab (Metric.sphere (0 : Euc 2) 1) := fun x _ y _ hEq => by
      ext i; fin_cases i
      · exact congrArg (fun z : Euc4 => z 0) hEq
      · exact congrArg (fun z : Euc4 => z 1) hEq
    exact exists_cinfFramedDisc_of_immersion_2_4 hr0 hK0 isOpen_univ hparab_cd.contMDiff.contMDiffOn
      hparab_imm (subset_univ _) hparab_disj hparab_small hparab_inj
  · have h0_disj : Disjoint ((fun _ : Euc 2 => (0 : Euc4)) '' Metric.closedBall (0 : Euc 2) 1) K0 := by
      rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ h; change 10 ≤ ‖(0 : Euc4)‖ at h; simp at h; linarith
    have h0_small : HasControlDiameter r0 δ0 ((fun _ : Euc 2 => (0 : Euc4)) '' Metric.closedBall (0 : Euc 2) 1) := by
      intro _ _ _ _; change dist (⟨0, le_rfl⟩ : HalfLine) ⟨0, le_rfl⟩ < 1; simp
    obtain ⟨g, U₁, hU₁, hD2U₁, _, hcl, _, _, himm, hfin, _⟩ :=
      exists_controlled_generic_immersion_of_continuous_disc_4d hr0 hK0 continuous_const h0_disj h0_small
        (by norm_num : (0 : ℝ) < 1 / 10)
    exact ⟨g, U₁, hU₁, hD2U₁, fun x hx => by simpa [dist_zero_right] using hcl x hx, himm, hfin⟩

end SmoothTransverseAndEndToEnd

end Poincare4DModern.DiffTop
