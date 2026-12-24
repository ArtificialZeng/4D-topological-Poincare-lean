import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Submission.P4D.Poincare4DModern.Core.SmoothFramedDET
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves
import Submission.P4D.Poincare4DModern.Core.StandardHandleDesign
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldTransversality4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Concrete `C^∞` Smooth Framed Controlled DET & BKKPR Prop. 16.1–16.2 Surgery Realization

This module upgrades `Core.SmoothFramedDET` to genuine **`C^∞` smooth framed immersions** matching
the smooth 4-manifold middle level `M_{1/2}` of a 5D smooth Morse cobordism, and constructs the
concrete smooth BKKPR Prop. 16.1 & Prop. 16.2 surgery primitives directly from smooth inputs:

1. **Part 1 — Explicit `C^∞` Hemisphere Charts of `S²` & Smooth Framed Immersions**:
   - `sphereS2HemispherePlus`, `sphereS2HemisphereMinus : Euc 2 → Euc 3`: explicit smooth inverse
     stereographic charts covering all of `SphereS2` on `Metric.closedBall 0 1`, proved `ContDiff ℝ ∞`.
   - `CInfFramedDisc b` & `CInfFramedSphere M K`: genuine `C^∞` framed immersions extending
     `FramedImmersedDisc b` and `FramedImmersedSphere M K`, automatically proving
     `IsSmooth2DTrace (Set.range f.core)` and `IsSmooth2DTrace (Set.range (g.parallelPushoff v))`!
   - `SmoothTransverseChart M K A B p`: concrete `SmoothChart4D M K` centered at `p` modeling a
     transverse crossing of smooth sheets `A` and `B` inside a controlled chart ball.

2. **Part 2 — `SmoothCInfDETInput`, Smooth General-Position Arcs & `SmoothCInfDETStatement`**:
   - `SmoothCInfDETInput r δ K ι`: genuine `C^∞` smooth framed discs & dual spheres with smooth
     transverse local charts at double points, projecting canonically to
     `ControlledSmoothFramedDETInput`.
   - `exists_smooth_guiding_arc_in_det`: connects any two distinct points in a connected open region
     by a topologically embedded arc avoiding any finite union of `disc` cores and `dual` push-offs.

3. **Part 3 — Concrete Smooth BKKPR Prop. 16.1 Tubing, Clifford-Torus Resolution & Prop. 16.2
   Disjoint Controlled Thickenings**:
   - `smooth_prop16_1_multi_tubing`: applies `Smooth4DSurgeryMoves.manifold_parallel_tubing_into_framed_dual`
     across ANY finite collection of transverse intersections of a smooth surface `S` with framed
     dual spheres `g_a`, producing disjoint compact annulus tubes + parallel push-offs disjoint from
     `K` with exact control diameter bound `≤ 3 * d`.
   - `smooth_prop16_1_multi_clifford`: applies `Smooth4DSurgeryMoves.manifold_clifford_torus_in_chart`
     across ANY finite collection of transverse double points `(C_m)`, producing embedded Clifford
     tori `T_m` and meridional discs `D_A, D_B` disjoint from `K` with exact control diameter `≤ 3 * d`.
   - `smooth_prop16_2_disjoint_controlled_neighborhoods`: packages locally finite pairwise disjoint
     compact Prop. 16.1 capped-surface configurations into pairwise disjoint, locally finite compact
     4D thickenings `N_i = closure (U_i) ⊆ M \ K` with `HasControlDiamLe r (prop16_2_const 1 * d) (N_i)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Smooth Hemisphere Charts of `S²` & `C^∞` Framed Immersions -/

section SmoothHemispheresAndImmersions

/-- Denominator `1 + u₀² + u₁²` for inverse stereographic projection of `S² ⊆ ℝ³`. -/
def stereoDenom (u : Euc 2) : ℝ :=
  1 + u 0 ^ 2 + u 1 ^ 2

lemma stereoDenom_pos (u : Euc 2) : 0 < stereoDenom u := by
  dsimp [stereoDenom]
  positivity

lemma stereoDenom_ne_zero (u : Euc 2) : stereoDenom u ≠ 0 :=
  (stereoDenom_pos u).ne'

/-- Explicit `C^∞` inverse stereographic chart `Euc 2 → Euc 3` covering the northern hemisphere
`{x ∈ S² | x₂ ≥ 0}` on `Metric.closedBall 0 1` (and all of `S² \ {(0, 0, -1)}` on `Euc 2`). -/
def sphereS2HemispherePlus (u : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![
    2 * u 0 / stereoDenom u,
    2 * u 1 / stereoDenom u,
    (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u
  ]

/-- Explicit `C^∞` inverse stereographic chart `Euc 2 → Euc 3` covering the southern hemisphere
`{x ∈ S² | x₂ ≤ 0}` on `Metric.closedBall 0 1` (and all of `S² \ {(0, 0, 1)}` on `Euc 2`). -/
def sphereS2HemisphereMinus (u : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![
    2 * u 0 / stereoDenom u,
    2 * u 1 / stereoDenom u,
    (u 0 ^ 2 + u 1 ^ 2 - 1) / stereoDenom u
  ]

private lemma contDiff_euc2_coord (i : Fin 2) : ContDiff ℝ ∞ (fun u : Euc 2 => u i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_stereoDenom : ContDiff ℝ ∞ stereoDenom := by
  unfold stereoDenom
  exact (contDiff_const.add ((contDiff_euc2_coord 0).pow 2)).add ((contDiff_euc2_coord 1).pow 2)

private lemma contDiff_toLp3 {f : Fin 3 → Euc 2 → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun u : Euc 2 => WithLp.toLp 2 (fun i : Fin 3 => f i u)) := by
  have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 3 => f i u) :=
    contDiff_pi.mpr hf
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

lemma contDiff_sphereS2HemispherePlus : ContDiff ℝ ∞ sphereS2HemispherePlus := by
  have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * u 0 / stereoDenom u) :=
    (contDiff_const.mul (contDiff_euc2_coord 0)).div contDiff_stereoDenom stereoDenom_ne_zero
  have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * u 1 / stereoDenom u) :=
    (contDiff_const.mul (contDiff_euc2_coord 1)).div contDiff_stereoDenom stereoDenom_ne_zero
  have h2 : ContDiff ℝ ∞ (fun u : Euc 2 => (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u) :=
    ((contDiff_const.sub ((contDiff_euc2_coord 0).pow 2)).sub
      ((contDiff_euc2_coord 1).pow 2)).div contDiff_stereoDenom stereoDenom_ne_zero
  have heq : sphereS2HemispherePlus = fun u : Euc 2 =>
      WithLp.toLp 2 (fun i : Fin 3 =>
        ![fun v => 2 * v 0 / stereoDenom v,
          fun v => 2 * v 1 / stereoDenom v,
          fun v => (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v] i u) := by
    funext u
    ext i
    fin_cases i <;> rfl
  rw [heq]
  exact contDiff_toLp3 fun i => by fin_cases i <;> assumption

lemma contDiff_sphereS2HemisphereMinus : ContDiff ℝ ∞ sphereS2HemisphereMinus := by
  have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * u 0 / stereoDenom u) :=
    (contDiff_const.mul (contDiff_euc2_coord 0)).div contDiff_stereoDenom stereoDenom_ne_zero
  have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * u 1 / stereoDenom u) :=
    (contDiff_const.mul (contDiff_euc2_coord 1)).div contDiff_stereoDenom stereoDenom_ne_zero
  have h2 : ContDiff ℝ ∞ (fun u : Euc 2 => (u 0 ^ 2 + u 1 ^ 2 - 1) / stereoDenom u) :=
    ((((contDiff_euc2_coord 0).pow 2).add ((contDiff_euc2_coord 1).pow 2)).sub
      contDiff_const).div contDiff_stereoDenom stereoDenom_ne_zero
  have heq : sphereS2HemisphereMinus = fun u : Euc 2 =>
      WithLp.toLp 2 (fun i : Fin 3 =>
        ![fun v => 2 * v 0 / stereoDenom v,
          fun v => 2 * v 1 / stereoDenom v,
          fun v => (v 0 ^ 2 + v 1 ^ 2 - 1) / stereoDenom v] i u) := by
    funext u
    ext i
    fin_cases i <;> rfl
  rw [heq]
  exact contDiff_toLp3 fun i => by fin_cases i <;> assumption

private lemma euc3_norm_sq (x : Euc 3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma sphereS2HemispherePlus_mem_sphere (u : Euc 2) :
    sphereS2HemispherePlus u ∈ SphereS2 := by
  rw [SphereS2, mem_sphere_zero_iff_norm]
  have hsq : ‖sphereS2HemispherePlus u‖ ^ 2 = 1 := by
    rw [euc3_norm_sq]
    have hd : stereoDenom u ≠ 0 := stereoDenom_ne_zero u
    dsimp [sphereS2HemispherePlus, stereoDenom] at *
    field_simp [hd]
    ring
  nlinarith [norm_nonneg (sphereS2HemispherePlus u)]

lemma sphereS2HemisphereMinus_mem_sphere (u : Euc 2) :
    sphereS2HemisphereMinus u ∈ SphereS2 := by
  rw [SphereS2, mem_sphere_zero_iff_norm]
  have hsq : ‖sphereS2HemisphereMinus u‖ ^ 2 = 1 := by
    rw [euc3_norm_sq]
    have hd : stereoDenom u ≠ 0 := stereoDenom_ne_zero u
    dsimp [sphereS2HemisphereMinus, stereoDenom] at *
    field_simp [hd]
    ring
  nlinarith [norm_nonneg (sphereS2HemisphereMinus u)]

/-- The two `C^∞` inverse stereographic charts on `Metric.closedBall 0 1 ⊆ Euc 2` cover ALL of
`SphereS2`! -/
theorem sphereS2_subset_hemisphere_cover (x : SphereS2) :
    (∃ u ∈ Metric.closedBall (0 : Euc 2) 1, sphereS2HemispherePlus u = x.1) ∨
    (∃ u ∈ Metric.closedBall (0 : Euc 2) 1, sphereS2HemisphereMinus u = x.1) := by
  have hxnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    rw [← euc3_norm_sq, hxnorm, one_pow]
  by_cases h2 : 0 ≤ x.1 2
  · left
    have hden_pos : 0 < 1 + x.1 2 := by linarith
    have hden_ne : 1 + x.1 2 ≠ 0 := hden_pos.ne'
    let u : Euc 2 := WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)]
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = (1 - x.1 2) / (1 + x.1 2) := by
      dsimp [u]
      field_simp [hden_ne]
      nlinarith [hxsq]
    have hu_le : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
      rw [hu_sq, div_le_one hden_pos]
      linarith
    have hu_ball : u ∈ Metric.closedBall (0 : Euc 2) 1 := by
      rw [mem_closedBall_zero_iff]
      have hnsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg u]
    refine ⟨u, hu_ball, ?_⟩
    have hst : stereoDenom u = 2 / (1 + x.1 2) := by
      unfold stereoDenom
      rw [add_assoc, hu_sq]
      field_simp [hden_ne]
      ring
    ext i
    fin_cases i
    · change 2 * u 0 / stereoDenom u = x.1 0
      rw [hst]
      change 2 * (x.1 0 / (1 + x.1 2)) / (2 / (1 + x.1 2)) = x.1 0
      field_simp [hden_ne]
    · change 2 * u 1 / stereoDenom u = x.1 1
      rw [hst]
      change 2 * (x.1 1 / (1 + x.1 2)) / (2 / (1 + x.1 2)) = x.1 1
      field_simp [hden_ne]
    · change (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = x.1 2
      have hnum : 1 - u 0 ^ 2 - u 1 ^ 2 = 2 * x.1 2 / (1 + x.1 2) := by
        have h1 : 1 - u 0 ^ 2 - u 1 ^ 2 = 1 - (u 0 ^ 2 + u 1 ^ 2) := by ring
        rw [h1, hu_sq]
        field_simp [hden_ne]
        ring
      rw [hnum, hst]
      field_simp [hden_ne]
  · right
    push Not at h2
    have hden_pos : 0 < 1 - x.1 2 := by linarith
    have hden_ne : 1 - x.1 2 ≠ 0 := hden_pos.ne'
    let u : Euc 2 := WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), x.1 1 / (1 - x.1 2)]
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = (1 + x.1 2) / (1 - x.1 2) := by
      dsimp [u]
      field_simp [hden_ne]
      nlinarith [hxsq]
    have hu_le : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
      rw [hu_sq, div_le_one hden_pos]
      linarith
    have hu_ball : u ∈ Metric.closedBall (0 : Euc 2) 1 := by
      rw [mem_closedBall_zero_iff]
      have hnsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg u]
    refine ⟨u, hu_ball, ?_⟩
    have hst : stereoDenom u = 2 / (1 - x.1 2) := by
      unfold stereoDenom
      rw [add_assoc, hu_sq]
      field_simp [hden_ne]
      ring
    ext i
    fin_cases i
    · change 2 * u 0 / stereoDenom u = x.1 0
      rw [hst]
      change 2 * (x.1 0 / (1 - x.1 2)) / (2 / (1 - x.1 2)) = x.1 0
      field_simp [hden_ne]
    · change 2 * u 1 / stereoDenom u = x.1 1
      rw [hst]
      change 2 * (x.1 1 / (1 - x.1 2)) / (2 / (1 - x.1 2)) = x.1 1
      field_simp [hden_ne]
    · change (u 0 ^ 2 + u 1 ^ 2 - 1) / stereoDenom u = x.1 2
      have hnum : u 0 ^ 2 + u 1 ^ 2 - 1 = 2 * x.1 2 / (1 - x.1 2) := by
        rw [hu_sq]
        field_simp [hden_ne]
        ring
      rw [hnum, hst]
      field_simp [hden_ne]

/-- Genuine `C^∞` normally framed immersed 2-disc `D² × D² → M \ K` extending a prescribed
framed boundary `b : FramedDiskBoundary M K`, witnessed by a global `C^∞` map `extMap : Euc 4 → M`
agreeing with `framing` on `handleToEuc4 '' StandardHandle`. -/
structure CInfFramedDisc {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) extends FramedImmersedDisc b where
  extMap : Euc4 → M
  contMDiff_extMap : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extMap
  extMap_eq : ∀ p : StandardHandle, extMap (handleToEuc4 p) = framing p

/-- The core of every `CInfFramedDisc` is automatically an `IsSmooth2DTrace` in `M`! -/
theorem CInfFramedDisc.isSmooth2DTrace_core {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (f : CInfFramedDisc b) :
    IsSmooth2DTrace (Set.range f.core) := by
  let emb0 : Euc 2 → Euc4 := fun u => euc2ProdToEuc4 (u, (0 : Euc 2))
  have hemb0_contDiff : ContDiff ℝ ∞ emb0 := by
    have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => (u, (0 : Euc 2))) :=
      contDiff_id.prodMk contDiff_const
    have h2 : ContDiff ℝ ∞ euc2ProdToEuc4 := by
      have hpi : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 =>
          fun i : Fin 4 => ![p.1 0, p.1 1, p.2 0, p.2 1] i) := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact (contDiff_euc2_coord 0).comp contDiff_fst
        · exact (contDiff_euc2_coord 1).comp contDiff_fst
        · exact (contDiff_euc2_coord 0).comp contDiff_snd
        · exact (contDiff_euc2_coord 1).comp contDiff_snd
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
    exact h2.comp h1
  let F : Euc 2 → M := f.extMap ∘ emb0
  have hF : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ F :=
    f.contMDiff_extMap.comp hemb0_contDiff.contMDiff
  have hrange : Set.range f.core = F '' Metric.closedBall (0 : Euc 2) 1 := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x.1, x.2, ?_⟩
      change f.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        f.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact f.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx⟩, ?_⟩
      change f.framing (⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩) =
        f.extMap (handleToEuc4 (⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      exact (f.extMap_eq (⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  rw [hrange]
  exact isSmooth2DTrace_of_contMDiff_euc2 hF (Metric.closedBall (0 : Euc 2) 1)

/-- Genuine `C^∞` normally framed immersed 2-sphere `S² × D² → M \ K` (`e(ν g) = 0`), witnessed by
a global `C^∞` map `extMap : Euc 3 × Euc 2 → M` agreeing with `framing` on `SphereS2 × ClosedD2`. -/
structure CInfFramedSphere (M : Type) [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (K : Set M) extends FramedImmersedSphere M K where
  extMap : Euc 3 × Euc 2 → M
  contMDiff_extMap : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc 4)) ∞ extMap
  extMap_eq : ∀ (x : SphereS2) (v : ClosedD2), extMap (x.1, v.1) = framing (x, v)

/-- Every parallel push-off `g.parallelPushoff v` (and in particular `g.core`) of a
`CInfFramedSphere` is automatically an `IsSmooth2DTrace` in `M`! -/
theorem CInfFramedSphere.isSmooth2DTrace_parallelPushoff {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) (v : ClosedD2) :
    IsSmooth2DTrace (Set.range (g.parallelPushoff v)) := by
  let Fp : Euc 2 → M := fun u => g.extMap (sphereS2HemispherePlus u, v.1)
  let Fm : Euc 2 → M := fun u => g.extMap (sphereS2HemisphereMinus u, v.1)
  have hFp : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ Fp :=
    g.contMDiff_extMap.comp (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff
  have hFm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ Fm :=
    g.contMDiff_extMap.comp (contDiff_sphereS2HemisphereMinus.prodMk contDiff_const).contMDiff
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

theorem CInfFramedSphere.isSmooth2DTrace_core {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : CInfFramedSphere M K) :
    IsSmooth2DTrace (Set.range g.core) :=
  g.isSmooth2DTrace_parallelPushoff ⟨0, mem_closedBall_self zero_le_one⟩

/-- A smooth local transverse crossing chart `C : SmoothChart4D M K` centered at a transverse
intersection point `p ∈ A ∩ B` of two smooth 2D sheets `A, B ⊆ M \ K`, with control diameter `< δ`
and chart scale satisfying `4 * C.scale ≤ C.radius` (so ALL `Smooth4DSurgeryMoves` chart operations
— Clifford torus, tubing, kink, push-down, boundary twist — apply directly inside `C`!). -/
structure SmoothTransverseChart {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ : ControlRadius) (K : Set M)
    (A B : Set M) (p : M) where
  chart : SmoothChart4D M K
  center_eq : chart.scaledEmbed 0 = p
  scale_four : 4 * chart.scale < chart.radius
  imgBall_small : HasControlDiameter r δ chart.imgBall
  planeA_subset : chart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 1) ⊆ A
  planeB_subset : chart.scaledEmbed '' (PlaneB ∩ Metric.closedBall (0 : Euc4) 1) ⊆ B

end SmoothHemispheresAndImmersions

/-! ## Part 2 — `SmoothCInfDETInput` & Smooth General-Position Arcs -/

section SmoothCInfDETSection

/-- **Genuine `C^∞` Smooth Framed Controlled Disc Embedding Input**:
Upgrades `ControlledSmoothFramedDETInput` so that all immersed discs `{f_i}` and algebraically
dual spheres `{g_i}` are genuine `C^∞` framed immersions (`CInfFramedDisc`, `CInfFramedSphere`)
and every recorded transverse intersection point carries a controlled `SmoothTransverseChart`! -/
structure SmoothCInfDETInput
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ : ControlRadius) (K : Set M) (ι : Type) where
  isClosed_K : IsClosed K
  proper_r : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine)
  continuous_r : Continuous r
  one_connected : IsDeltaOneConnected r δ
  boundary : ι → FramedDiskBoundary M K
  pairwise_disjoint_boundary : Pairwise (fun i j =>
    Disjoint (Set.range (boundary i).map) (Set.range (boundary j).map))
  discCInf : ∀ i, CInfFramedDisc (boundary i)
  disc_small : ∀ i, HasControlDiameter r δ (Set.range (discCInf i).framing)
  dualCInf : ι → CInfFramedSphere M K
  dual_small : ∀ i, HasControlDiameter r δ (Set.range (dualCInf i).framing)
  locally_finite : LocallyFinite (fun i =>
    Set.range (discCInf i).framing ∪ Set.range (dualCInf i).framing)
  diag_dual : ∀ i, SignedDeltaAlgebraicallyDual r δ K (discCInf i).core (dualCInf i).core
  off_diag_trivial : ∀ i j, i ≠ j →
    SignedDeltaAlgebraicallyTrivial r δ K (discCInf i).core (dualCInf j).core
  dual_off_diag_trivial : ∀ i j, i ≠ j →
    SignedDeltaAlgebraicallyTrivial r δ K (dualCInf i).core (dualCInf j).core
  dual_self_trivial : ∀ i, SignedSelfIntersectionTrivial r δ K (dualCInf i).core
  diag_charts : ∀ (i : ι) (p : (diag_dual i).points),
    SmoothTransverseChart r δ K
      (Set.range (discCInf i).core) (Set.range (dualCInf i).core) ((discCInf i).core p.1.1)
  off_diag_charts : ∀ (i j : ι) (hij : i ≠ j) (p : (off_diag_trivial i j hij).points),
    SmoothTransverseChart r δ K
      (Set.range (discCInf i).core) (Set.range (dualCInf j).core) ((discCInf i).core p.1.1)
  dual_off_diag_charts : ∀ (i j : ι) (hij : i ≠ j) (p : (dual_off_diag_trivial i j hij).points),
    SmoothTransverseChart r δ K
      (Set.range (dualCInf i).core) (Set.range (dualCInf j).core) ((dualCInf i).core p.1.1)
  dual_self_charts : ∀ (i : ι) (p : {q : SphereS2 × SphereS2 |
      q.1 ≠ q.2 ∧ (dualCInf i).core q.1 = (dualCInf i).core q.2}),
    SmoothTransverseChart r δ K
      (Set.range (dualCInf i).core) (Set.range (dualCInf i).core) ((dualCInf i).core p.1.1)

/-- Canonical forgetful projection `SmoothCInfDETInput → ControlledSmoothFramedDETInput`. -/
def SmoothCInfDETInput.toControlledSmoothFramedDETInput
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι) :
    ControlledSmoothFramedDETInput r δ K ι where
  isClosed_K := P.isClosed_K
  proper_r := P.proper_r
  continuous_r := P.continuous_r
  one_connected := P.one_connected
  boundary := P.boundary
  pairwise_disjoint_boundary := P.pairwise_disjoint_boundary
  disc := fun i => (P.discCInf i).toFramedImmersedDisc
  disc_small := P.disc_small
  dual := fun i => (P.dualCInf i).toFramedImmersedSphere
  dual_small := P.dual_small
  locally_finite := P.locally_finite
  diag_dual := P.diag_dual
  off_diag_trivial := P.off_diag_trivial
  dual_off_diag_trivial := P.dual_off_diag_trivial
  dual_self_trivial := P.dual_self_trivial

/-- The **`C^∞` Smooth Framed Controlled Disc Embedding Theorem** statement. -/
def SmoothCInfDETStatement : Prop :=
  ∀ (ε : ControlRadius), ∃ (δ : ControlRadius),
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      (r : M → HalfLine) (K : Set M) (ι : Type)
      (P : SmoothCInfDETInput r δ K ι),
      Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε)

/-- Every finite union of disc cores and dual parallel push-offs from `SmoothCInfDETInput` is
automatically an `IsSmooth2DTrace` in `M`! -/
theorem SmoothCInfDETInput.isSmooth2DTrace_finite_surfaces
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι)
    (I_disc : Finset ι)
    (I_dual : Finset (ι × ClosedD2)) :
    IsSmooth2DTrace
      ((⋃ i ∈ I_disc, Set.range (P.discCInf i).core) ∪
       (⋃ iv ∈ I_dual, Set.range ((P.dualCInf iv.1).parallelPushoff iv.2))) :=
  (isSmooth2DTrace_biUnion_finset I_disc fun i _ => (P.discCInf i).isSmooth2DTrace_core).union
    (isSmooth2DTrace_biUnion_finset I_dual fun iv _ =>
      (P.dualCInf iv.1).isSmooth2DTrace_parallelPushoff iv.2)

/-- **Smooth 4D General-Position Guiding Arc Avoiding Disc Cores & Dual Push-Offs**:
Inside ANY open subset `W ⊆ M \ K` of a `SmoothCInfDETInput`, any continuous path `α₀` in `W`
between distinct endpoints `α₀ 0 ≠ α₀ 1` can be replaced by a **topologically embedded arc**
`α : C(unitInterval, M)` inside `W` with the same endpoints whose interior avoids any finite union
of disc cores and dual parallel push-offs, with `< ε` control! -/
theorem SmoothCInfDETInput.exists_embedded_arc_avoiding_surfaces
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι)
    (ε : ControlRadius)
    {W : Set M} (hW : IsOpen W)
    (α₀ : C(unitInterval, M)) (hα₀W : ∀ t : unitInterval, α₀ t ∈ W)
    (hne : α₀ 0 ≠ α₀ 1)
    (I_disc : Finset ι) (I_dual : Finset (ι × ClosedD2)) :
    ∃ α : C(unitInterval, M),
      Topology.IsEmbedding α ∧
      α 0 = α₀ 0 ∧ α 1 = α₀ 1 ∧
      (∀ t : unitInterval, α t ∈ W) ∧
      Disjoint (α '' Set.Ioo (0 : unitInterval) 1)
        ((⋃ i ∈ I_disc, Set.range (P.discCInf i).core) ∪
         (⋃ iv ∈ I_dual, Set.range ((P.dualCInf iv.1).parallelPushoff iv.2))) ∧
      (∀ t : unitInterval, ∃ s : unitInterval,
        dist (r (α t)) (r (α₀ s)) < ε (r (α₀ s)) ∧
        dist (r (α₀ s)) (r (α t)) < ε (r (α t))) :=
  exists_embedded_arc_avoiding_surfaces_4d r P.continuous_r ε hW α₀ hα₀W hne
    (P.isSmooth2DTrace_finite_surfaces I_disc I_dual)

end SmoothCInfDETSection

/-! ## Part 3 — Concrete Smooth BKKPR Prop. 16.1 Tubing, Clifford Tori & Prop. 16.2 Thickenings -/

section ConcreteSmoothProp16

/-- **Concrete Multi-Point Smooth Parallel Tubing (BKKPR Prop. 16.1 Step 1)**:
Given a smooth surface `S ⊆ M \ K` meeting finitely many framed dual spheres `g_a` (`a : Fin m`) at
points `p_a = g_a.core u_a ∈ S` with smooth local charts `C_a : SmoothChart4D M K` (`C_a.scaledEmbed 0 = p_a`)
and multiplicities `k_a` (for parallel push-offs `v_a : Fin (k_a) → ClosedD2`), executes
`manifold_parallel_tubing_into_framed_dual` simultaneously at EVERY `a : Fin m`, producing compact
annulus tubes `tubes a j ⊆ C_a.imgBall \ K` disjoint from `PlaneA` and pairwise disjoint within
each chart, with total control diameter bounded by `3 * d` whenever `S`, each `g_a.framing`, and
each `C_a.imgBall` has `r`-diameter `≤ d`! -/
theorem smooth_prop16_1_multi_tubing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {S : Set M} (hS_disjK : Disjoint S K)
    {m : ℕ}
    (g : Fin m → FramedImmersedSphere M K)
    (u : Fin m → SphereS2)
    (p : Fin m → M)
    (hp : ∀ a, p a = (g a).core (u a))
    (hpS : ∀ a, p a ∈ S)
    (C : Fin m → SmoothChart4D M K)
    (hC0 : ∀ a, (C a).scaledEmbed 0 = p a)
    (k : Fin m → ℕ)
    (v : ∀ a, Fin (k a) → ClosedD2) :
    ∃ (R : Fin m → ℝ) (hR : ∀ a, 0 < R a)
      (tubes : ∀ a, Fin (k a) → Set M),
      (∀ a j, tubes a j ⊆ (C a).imgBall) ∧
      (∀ a j, Disjoint (tubes a j) K) ∧
      (∀ a j, IsCompact (tubes a j)) ∧
      (∀ a j, Disjoint (tubes a j)
        (((C a).rescale (R a) (hR a)).scaledEmbed ''
          (PlaneA ∩ Metric.closedBall (0 : Euc4) (R a)))) ∧
      (∀ a, Pairwise (fun j₁ j₂ => Disjoint (tubes a j₁) (tubes a j₂))) ∧
      (∀ a j, Nonempty (tubes a j ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
      let tubedAll : Set M :=
        S ∪ (⋃ a, ⋃ j, tubes a j) ∪ (⋃ a, ⋃ j, Set.range ((g a).parallelPushoff (v a j)))
      Disjoint tubedAll K ∧
      (∀ (r : M → HalfLine) (d : ℝ), 0 ≤ d →
        HasControlDiamLe r d S →
        (∀ a, HasControlDiamLe r d (Set.range (g a).framing)) →
        (∀ a, HasControlDiamLe r d (C a).imgBall) →
        HasControlDiamLe r (3 * d) tubedAll) := by
  have hone : ∀ a : Fin m,
      ∃ (Ra : ℝ) (hRa : 0 < Ra) (ta : Fin (k a) → Set M),
        (∀ j, ta j ⊆ (C a).imgBall) ∧
        (∀ j, ta j ⊆ (C a).imgBall \ K) ∧
        (∀ j, IsCompact (ta j)) ∧
        (∀ j, Disjoint (ta j)
          (((C a).rescale Ra hRa).scaledEmbed ''
            (PlaneA ∩ Metric.closedBall (0 : Euc4) Ra))) ∧
        Pairwise (fun j₁ j₂ => Disjoint (ta j₁) (ta j₂)) ∧
        (∀ j, Nonempty (ta j ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) := by
    intro a
    obtain ⟨Ra, hRa, ta, hsub, hUK, hcpt, hdisjA, hpair, hhom, _, _⟩ :=
      manifold_parallel_tubing_into_framed_dual (g a) (hp a) (hpS a) (C a) (hC0 a) Subset.rfl
        (k a) (v a)
    exact ⟨Ra, hRa, ta, hsub, hUK, hcpt, hdisjA, hpair, hhom⟩
  choose R hR tubes hsub hUK hcpt hdisjA hpair hhom using hone
  refine ⟨R, hR, tubes, hsub,
    fun a j => (C a).disjoint_K.mono_left (hsub a j),
    hcpt, hdisjA, hpair, hhom, ?_, ?_⟩
  · refine Disjoint.union_left (Disjoint.union_left hS_disjK ?_) ?_
    · exact disjoint_iUnion_left.mpr fun a => disjoint_iUnion_left.mpr fun j =>
        (C a).disjoint_K.mono_left (hsub a j)
    · exact disjoint_iUnion_left.mpr fun a => disjoint_iUnion_left.mpr fun j =>
        (g a).parallelPushoff_disjoint_K (v a j)
  · intro r d hd hSd hgd hCd
    let leaves : Fin m ⊕ Fin m → Set M :=
      Sum.elim (fun a => (C a).imgBall) (fun a => Set.range (g a).framing)
    have hstar : HasControlDiamLe r (d + 2 * d) (S ∪ ⋃ s, leaves s) :=
      HasControlDiamLe.biUnion_star hd hSd
        (fun s => by rcases s with a | a; exact hCd a; exact hgd a)
        (fun s => by
          rcases s with a | a
          · exact ⟨p a, hpS a, (C a).imgOpenBall_subset_imgBall
              (hC0 a ▸ (C a).center_mem_imgOpenBall)⟩
          · exact ⟨p a, hpS a, (g a).range_core_subset ⟨u a, (hp a).symm⟩⟩)
    have hsub_all : S ∪ (⋃ a, ⋃ j, tubes a j) ∪
        (⋃ a, ⋃ j, Set.range ((g a).parallelPushoff (v a j))) ⊆ S ∪ ⋃ s, leaves s := by
      intro z hz
      rcases hz with (hzS | hzT) | hzP
      · exact Or.inl hzS
      · rcases mem_iUnion.mp hzT with ⟨a, ha⟩
        rcases mem_iUnion.mp ha with ⟨j, hj⟩
        exact Or.inr (mem_iUnion.mpr ⟨Sum.inl a, hsub a j hj⟩)
      · rcases mem_iUnion.mp hzP with ⟨a, ha⟩
        rcases mem_iUnion.mp ha with ⟨j, hj⟩
        exact Or.inr (mem_iUnion.mpr ⟨Sum.inr a, (g a).range_parallelPushoff_subset (v a j) hj⟩)
    have h3 : d + 2 * d = 3 * d := by ring
    rw [h3] at hstar
    exact hstar.mono hsub_all

/-- **Concrete Multi-Point Smooth Clifford-Torus Resolution (BKKPR Prop. 16.1 Step 2)**:
At finitely many transverse double points `p_a ∈ S` (`a : Fin m`) equipped with smooth 4D charts
`C_a : SmoothChart4D M K` (`C_a.scaledEmbed 0 = p_a`, `4 * C_a.scale ≤ C_a.radius`), invokes
`Smooth4DSurgeryMoves.manifold_clifford_torus_in_chart` at every double point, producing concrete
`ManifoldCliffordTorusData` (embedded Clifford torus `T_a` + meridional discs `D_A, D_B` transversely
meeting the two sheets, all inside `C_a.imgBall \ K`) with exact total control diameter `≤ 3 * d`! -/
theorem smooth_prop16_1_multi_clifford
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {S : Set M} (hS_disjK : Disjoint S K)
    {m : ℕ}
    (p : Fin m → M)
    (hpS : ∀ a, p a ∈ S)
    (C : Fin m → SmoothChart4D M K)
    (hC0 : ∀ a, (C a).scaledEmbed 0 = p a)
    (hC4 : ∀ a, 4 * (C a).scale < (C a).radius) :
    ∃ CT : ∀ a : Fin m, ManifoldCliffordTorusData (C a),
      let resolved : Set M :=
        S ∪ ⋃ a : Fin m, (CT a).torus ∪ (CT a).capA ∪ (CT a).capB
      Disjoint resolved K ∧
      (∀ (r : M → HalfLine) (d : ℝ), 0 ≤ d →
        HasControlDiamLe r d S →
        (∀ a, HasControlDiamLe r d (C a).imgBall) →
        HasControlDiamLe r (3 * d) resolved) := by
  have hone : ∀ a : Fin m, Nonempty (ManifoldCliffordTorusData (C a)) := fun a =>
    manifold_clifford_torus_in_chart (C a) (hC4 a)
  let CT : ∀ a : Fin m, ManifoldCliffordTorusData (C a) :=
    fun a => (hone a).some
  have hCT_subBall : ∀ a : Fin m, (CT a).torus ∪ (CT a).capA ∪ (CT a).capB ⊆ (C a).imgBall := by
    intro a
    have h4 : (C a).scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ⊆ (C a).imgBall :=
      (C a).scaledEmbed_subset_imgBall (hC4 a).le
    exact union_subset (union_subset ((CT a).torus_subset.trans h4)
      ((CT a).capA_subset.trans h4)) ((CT a).capB_subset.trans h4)
  refine ⟨CT, ?_, ?_⟩
  · refine Disjoint.union_left hS_disjK (disjoint_iUnion_left.mpr fun a => ?_)
    exact (C a).disjoint_K.mono_left (hCT_subBall a)
  · intro r d hd hSd hCd
    have hstar : HasControlDiamLe r (d + 2 * d) (S ∪ ⋃ a : Fin m, (C a).imgBall) :=
      HasControlDiamLe.biUnion_star hd hSd hCd fun a =>
        ⟨p a, hpS a, (C a).imgOpenBall_subset_imgBall (hC0 a ▸ (C a).center_mem_imgOpenBall)⟩
    have hsub_all : S ∪ (⋃ a : Fin m, (CT a).torus ∪ (CT a).capA ∪ (CT a).capB) ⊆
        S ∪ ⋃ a : Fin m, (C a).imgBall := by
      intro z hz
      rcases hz with hzS | hzCT
      · exact Or.inl hzS
      · rcases mem_iUnion.mp hzCT with ⟨a, ha⟩
        exact Or.inr (mem_iUnion.mpr ⟨a, hCT_subBall a ha⟩)
    have h3 : d + 2 * d = 3 * d := by ring
    rw [h3] at hstar
    exact hstar.mono hsub_all

/-- **Concrete Prop. 16.2 Disjoint Controlled 4D Thickenings from `SmoothCInfDETInput`**:
Given ANY locally finite, pairwise disjoint compact Prop. 16.1 capped-surface configurations
`C i ⊆ M \ K` extending the framed disc boundaries `Set.range (P.boundary i).map` with
`HasControlDiamLe r (prop16_1_const 1 * d) (C i)` (`0 < d`), produces pairwise disjoint, locally
finite open 4-manifold neighborhoods `U i` with compact closures `N i = closure (U i) ⊆ M \ K`
satisfying:
- `Set.range (P.boundary i).map ⊆ U i` and `C i ⊆ U i`,
- `Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j)))`,
- `LocallyFinite (fun i => closure (U i))`,
- `∀ i, HasControlDiamLe r (prop16_2_const 1 * d) (closure (U i))` (`≤ 15 * d`)! -/
theorem smooth_prop16_2_disjoint_controlled_neighborhoods
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι)
    (C : ι → Set M)
    (hBdry_sub : ∀ i, Set.range (P.boundary i).map ⊆ C i)
    (hC_cpt : ∀ i, IsCompact (C i))
    (hC_disjK : ∀ i, Disjoint (C i) K)
    (hC_pair : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hC_lf : LocallyFinite C)
    {d : ℝ} (hd : 0 < d)
    (hC_diam : ∀ i, HasControlDiamLe r (prop16_1_const 1 * d) (C i)) :
    ∃ U : ι → Set M,
      (∀ i, IsOpen (U i)) ∧
      (∀ i, C i ⊆ U i) ∧
      (∀ i, Set.range (P.boundary i).map ⊆ U i) ∧
      (∀ i, IsCompact (closure (U i))) ∧
      Pairwise (fun i j => Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite (fun i => closure (U i)) ∧
      (∀ i, Disjoint (closure (U i)) K) ∧
      (∀ i, HasControlDiamLe r (prop16_2_const 1 * d) (closure (U i))) := by
  obtain ⟨U, hU_open, hCU, hCoreU, hcl_cpt, _, hcl_pair, _, hcl_lf, hcl_disjK, _, hdiam⟩ :=
    controlled_prop16_2_disjoint_thickenings P.continuous_r P.isClosed_K C
      (fun i => Set.range (P.boundary i).map) hBdry_sub hC_cpt hC_disjK hC_pair hC_lf hd
  exact ⟨U, hU_open, hCU, hCoreU, hcl_cpt, hcl_pair, hcl_lf, hcl_disjK, fun i => hdiam i (hC_diam i)⟩

end ConcreteSmoothProp16

end Poincare4DModern.Core
