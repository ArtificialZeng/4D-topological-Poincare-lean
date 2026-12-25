import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalGeomData5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Annular Framed Sphere Pushoffs, Symmetric Double-Tubed Framed Necks,
and Explicit 3-Stage Nullhomotopy Upgrade (`doubleTubed_to_cinfFramedSphere_4d`)

This module supplies Part 3A–3C of the unconditional BKKPR Chapter 20 Step 3 bridge for
genuinely **non-nullhomotopic** middle-level 2-spheres `G : AnnularCInfFramedSphere M K`:

1. **Part 3A — Annular Framed Sphere Operations & Opposite-Sign Parallel Pushoff Pairs**:
   - `reflectZEuc3CLE`, `reflectZSphereS2`, `rotY90Euc3CLE`, `rotY90SphereS2`,
     `AnnularCInfFramedSphere.shiftFrame`, `AnnularCInfFramedSphere.reverseOrient`,
     `AnnularCInfFramedSphere.reverseOrientZ`, `AnnularCInfFramedSphere.rotY90`,
     bijective `fderiv` preservation, and exact `manifoldTransverseSign4D` orientation-reversal
     and hemisphere-invariance theorems.
   - `exists_oppositeSign_annular_parallelPushoff_pair_4d`: for ANY embedded (possibly
     non-nullhomotopic!) `G : AnnularCInfFramedSphere M K`, produces opposite-sign disjoint
     parallel pushoffs `gPos = G.shiftFrame v₁ r₀` and `gNeg = (G.shiftFrame v₂ r₀).reverseOrientZ`
     with `∑(gPos ∩ T_b) + ∑(gNeg ∩ T_b) = 0` for every finite family of transverse targets `T_b`!

2. **Part 3B — Symmetric 3-Zone Double-Tubed Annular Framed Necks (`DoubleTubedAnnularNeckData`)**:
   - Glues a nullhomotopic local Clifford dual `L` (middle belt `|z| < 3/8`) to `gPos` (north cap
     `z > 5/8`) and `gNeg` (south cap `z < -5/8`) along two smooth framed necks `N₁, N₂` (centered
     at `z = ±1/2`), using radial normalization `‖x‖⁻¹ • x` so `extMap` is `C^∞` on ALL of
     `annularSphereDomain`!
   - Proves `bijective_fderiv` preservation and `doubleTube_algebraic_duality_annular_4d`
     (`∑(α ∩ dual) = ∑(α ∩ L)` for every smooth surface `α` avoiding the necks with
     `∑(α ∩ gPos) + ∑(α ∩ gNeg) = 0`).

3. **Part 3C — Explicit 3-Stage Nullhomotopy Contraction (`doubleTubed_nullhomotopic_4d` &
   `doubleTubed_to_cinfFramedSphere_4d`)**:
   - Even when the partner sphere `G` is **NOT** nullhomotopic (`[G] ≠ 0 ∈ π₂(M)`!), contracts
     `(L #_{N₁} gPos #_{N₂} gNeg).core` to a point in 3 explicit stages:
     - Stage 1: linearly pinch both necks inside `N₁.ψ(Euc4), N₂.ψ(Euc4)` to closed solid caps +
       1D center-line arcs `α₁, α₂`.
     - Stage 2: contract `L.core` via `H_L` AND linearly slide the fiber vectors `(1 - t) • v₁`,
       `(1 - t) • v₂` to `0` inside `G.framing`.
     - Stage 3: contract the resulting 1D loop in `M` via `hfill_M`, leaving a `z ↦ -z` mirror-symmetric
       map factoring through `ClosedD2`, which contracts linearly in 1 step!
   - Feeds the resulting `C(Metric.closedBall (0 : Euc 3) 1, M)` into
     `AnnularCInfFramedSphere.toCInfFramedSphere_of_nullhomotopic` to obtain a **GENUINE
     `CInfFramedSphere M K_W`** with IDENTICAL `framing`, `core`, `sphereLocalCoreMap4D`,
     `sphereLocalFramedMap4D`, and `bijective_fderiv`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Part 3A — Annular Framed Sphere Operations & Opposite-Sign Parallel Pushoff Pairs -/

section Part3AAnnularPushoffs

/-- South pole `(0, 0, -1)` on `SphereS2`. -/
def southPoleS2 : SphereS2 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), 0, -1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩

lemma annularSphereLocalCoreMap4D_apply_coord
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (w : SphereS2) :
    annularSphereLocalCoreMap4D g w (sphereLocalCoord4D w) = g.core w := by
  change g.extMap (sphereLocalParam4D w (sphereLocalCoord4D w), 0) = g.core w
  rw [sphereLocalParam4D_apply_coord]; exact g.extMap_eq w ⟨0, mem_closedBall_self zero_le_one⟩

private lemma manifoldTransverseSign4D_swap_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2} (hEq : α x = β y) :
    manifoldTransverseSign4D orient β α y x = manifoldTransverseSign4D orient α β x y := by
  unfold manifoldTransverseSign4D; rw [← hEq]; dsimp only; congr 1
  exact transverseSign_swap_4d ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y

/-- Orthogonal reflection `(x₀, x₁, x₂) ↦ (x₀, x₁, -x₂)` on `Euc 3`. -/
def reflectZEuc3CLE : Euc 3 ≃L[ℝ] Euc 3 :=
  ({ toFun := fun x => WithLp.toLp 2 ![x 0, x 1, -x 2]
     invFun := fun x => WithLp.toLp 2 ![x 0, x 1, -x 2]
     left_inv := fun x => by ext i; fin_cases i <;> simp
     right_inv := fun x => by ext i; fin_cases i <;> simp
     map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
     map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
    Euc 3 ≃ₗ[ℝ] Euc 3).toContinuousLinearEquiv

lemma reflectZEuc3CLE_norm (x : Euc 3) : ‖reflectZEuc3CLE x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [reflectZEuc3CLE]

lemma reflectZEuc3CLE_ne_zero {x : Euc 3} (hx : x ≠ 0) : reflectZEuc3CLE x ≠ 0 := fun h =>
  hx (reflectZEuc3CLE.injective (h.trans (map_zero _).symm))

/-- Induced involutive homeomorphism `SphereS2 ≃ₜ SphereS2` reversing `z ↦ -z`. -/
def reflectZSphereS2 : SphereS2 ≃ₜ SphereS2 where
  toFun := fun x => ⟨reflectZEuc3CLE x.1, by
    rw [mem_sphere_zero_iff_norm, reflectZEuc3CLE_norm]; exact mem_sphere_zero_iff_norm.mp x.2⟩
  invFun := fun x => ⟨reflectZEuc3CLE x.1, by
    rw [mem_sphere_zero_iff_norm, reflectZEuc3CLE_norm]; exact mem_sphere_zero_iff_norm.mp x.2⟩
  left_inv := fun x => Subtype.ext (reflectZEuc3CLE.left_inv x.1)
  right_inv := fun x => Subtype.ext (reflectZEuc3CLE.right_inv x.1)
  continuous_toFun := Continuous.subtype_mk (reflectZEuc3CLE.continuous.comp continuous_subtype_val)
    (fun x => by
      rw [mem_sphere_zero_iff_norm]; change ‖reflectZEuc3CLE x.1‖ = 1
      rw [reflectZEuc3CLE_norm]; exact mem_sphere_zero_iff_norm.mp x.2)
  continuous_invFun := Continuous.subtype_mk (reflectZEuc3CLE.continuous.comp continuous_subtype_val)
    (fun x => by
      rw [mem_sphere_zero_iff_norm]; change ‖reflectZEuc3CLE x.1‖ = 1
      rw [reflectZEuc3CLE_norm]; exact mem_sphere_zero_iff_norm.mp x.2)

lemma reflectZSphereS2_invol (x : SphereS2) : reflectZSphereS2 (reflectZSphereS2 x) = x :=
  Subtype.ext (reflectZEuc3CLE.left_inv x.1)

/-- `SO(3)` 90-degree rotation `(x₀, x₁, x₂) ↦ (x₀, x₂, -x₁)` mapping `northPoleS2 = (0,0,1)` to `(0,1,0)`
(equator!) and `(0, ±1, 0)` to `(0, 0, ∓1)` (poles!). -/
def rotX90Euc3CLE : Euc 3 ≃L[ℝ] Euc 3 :=
  ({ toFun := fun x => WithLp.toLp 2 ![x 0, x 2, -x 1]
     invFun := fun x => WithLp.toLp 2 ![x 0, -x 2, x 1]
     left_inv := fun x => by ext i; fin_cases i <;> simp
     right_inv := fun x => by ext i; fin_cases i <;> simp
     map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
     map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
    Euc 3 ≃ₗ[ℝ] Euc 3).toContinuousLinearEquiv

lemma rotX90Euc3CLE_norm (x : Euc 3) : ‖rotX90Euc3CLE x‖ = ‖x‖ := by
  change ‖(WithLp.toLp 2 ![x 0, x 2, -x 1] : Euc 3)‖ = ‖x‖
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, neg_sq]
  congr 1; ring

def rotX90SphereS2 : SphereS2 ≃ₜ SphereS2 where
  toFun := fun x => ⟨rotX90Euc3CLE x.1, by
    rw [mem_sphere_zero_iff_norm, rotX90Euc3CLE_norm]; exact mem_sphere_zero_iff_norm.mp x.2⟩
  invFun := fun x => ⟨rotX90Euc3CLE.symm x.1, by
    rw [mem_sphere_zero_iff_norm]
    have h := rotX90Euc3CLE_norm (rotX90Euc3CLE.symm x.1)
    rw [rotX90Euc3CLE.apply_symm_apply] at h
    rw [← h]; exact mem_sphere_zero_iff_norm.mp x.2⟩
  left_inv := fun x => Subtype.ext (rotX90Euc3CLE.left_inv x.1)
  right_inv := fun x => Subtype.ext (rotX90Euc3CLE.right_inv x.1)
  continuous_toFun := Continuous.subtype_mk (rotX90Euc3CLE.continuous.comp continuous_subtype_val)
    (fun x => by
      rw [mem_sphere_zero_iff_norm]; change ‖rotX90Euc3CLE x.1‖ = 1
      rw [rotX90Euc3CLE_norm]; exact mem_sphere_zero_iff_norm.mp x.2)
  continuous_invFun := Continuous.subtype_mk (rotX90Euc3CLE.symm.continuous.comp continuous_subtype_val)
    (fun x => by
      rw [mem_sphere_zero_iff_norm]; change ‖rotX90Euc3CLE.symm x.1‖ = 1
      have h := rotX90Euc3CLE_norm (rotX90Euc3CLE.symm x.1)
      rw [rotX90Euc3CLE.apply_symm_apply] at h
      rw [← h]; exact mem_sphere_zero_iff_norm.mp x.2)

/-- Orientation reversal on `AnnularCInfFramedSphere M K` via `x₀ ↦ -x₀` (preserving `z = x 2`!). -/
def AnnularCInfFramedSphere.reverseOrient
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) : AnnularCInfFramedSphere M K where
  framing :=
    { toFun := fun p => g.framing (reflectX0SphereS2 p.1, p.2)
      continuous_toFun := g.framing.continuous.comp
        ((reflectX0SphereS2.continuous.comp continuous_fst).prodMk continuous_snd) }
  disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨⟨w, v⟩, rfl⟩; exact ⟨(reflectX0SphereS2 w, v), rfl⟩)
  locally_injective := fun p => by
    obtain ⟨U, hU, hU_inj⟩ := g.locally_injective (reflectX0SphereS2 p.1, p.2)
    let φ : SphereS2 × ClosedD2 ≃ₜ SphereS2 × ClosedD2 := reflectX0SphereS2.prodCongr (Homeomorph.refl ClosedD2)
    refine ⟨φ ⁻¹' U, φ.continuous.continuousAt.preimage_mem_nhds hU,
      fun a ha b hb hEq => φ.injective (hU_inj ha hb hEq)⟩
  extMap := fun p => g.extMap (reflectX0Euc3CLE p.1, p.2)
  contMDiffOn_extMap := g.contMDiffOn_extMap.comp
    (reflectX0Euc3CLE.contDiff.comp contDiff_fst |>.prodMk contDiff_snd).contMDiff.contMDiffOn
    (fun p hp => ⟨fun h0 => hp.1 (reflectX0Euc3CLE.injective (h0.trans (map_zero _).symm)), trivial⟩)
  extMap_eq := fun x v => g.extMap_eq (reflectX0SphereS2 x) v

/-- Orientation reversal on `AnnularCInfFramedSphere M K` via `z ↦ -z` (`reflectZEuc3CLE`):
reverses orientation while swapping `northPoleS2 ↔ southPoleS2`! -/
def AnnularCInfFramedSphere.reverseOrientZ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) : AnnularCInfFramedSphere M K where
  framing :=
    { toFun := fun p => g.framing (reflectZSphereS2 p.1, p.2)
      continuous_toFun := g.framing.continuous.comp
        ((reflectZSphereS2.continuous.comp continuous_fst).prodMk continuous_snd) }
  disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨⟨w, v⟩, rfl⟩; exact ⟨(reflectZSphereS2 w, v), rfl⟩)
  locally_injective := fun p => by
    obtain ⟨U, hU, hU_inj⟩ := g.locally_injective (reflectZSphereS2 p.1, p.2)
    let φ : SphereS2 × ClosedD2 ≃ₜ SphereS2 × ClosedD2 := reflectZSphereS2.prodCongr (Homeomorph.refl ClosedD2)
    refine ⟨φ ⁻¹' U, φ.continuous.continuousAt.preimage_mem_nhds hU,
      fun a ha b hb hEq => φ.injective (hU_inj ha hb hEq)⟩
  extMap := fun p => g.extMap (reflectZEuc3CLE p.1, p.2)
  contMDiffOn_extMap := g.contMDiffOn_extMap.comp
    (reflectZEuc3CLE.contDiff.comp contDiff_fst |>.prodMk contDiff_snd).contMDiff.contMDiffOn
    (fun p hp => ⟨reflectZEuc3CLE_ne_zero hp.1, trivial⟩)
  extMap_eq := fun x v => g.extMap_eq (reflectZSphereS2 x) v

/-- Fiber shift & rescaling `AnnularCInfFramedSphere.shiftFrame`:
`(w, u) ↦ g.framing (w, v₀ + r₀ • u)` for `r₀ > 0` and `‖v₀‖ + r₀ ≤ 1`. -/
def AnnularCInfFramedSphere.shiftFrame
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    AnnularCInfFramedSphere M K where
  framing :=
    { toFun := fun p => g.framing (p.1, ⟨v₀ + r₀ • p.2.1, by
        rw [mem_closedBall_zero_iff]
        calc ‖v₀ + r₀ • p.2.1‖ ≤ ‖v₀‖ + ‖r₀ • p.2.1‖ := norm_add_le _ _
          _ = ‖v₀‖ + r₀ * ‖p.2.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
          _ ≤ ‖v₀‖ + r₀ * 1 := by
              have hu := mem_closedBall_zero_iff.mp p.2.2; nlinarith
          _ ≤ 1 := by linarith⟩)
      continuous_toFun := g.framing.continuous.comp
        (continuous_fst.prodMk (Continuous.subtype_mk
          (f := fun p : SphereS2 × ClosedD2 => v₀ + r₀ • p.2.1)
          (continuous_const.add ((continuous_subtype_val.comp continuous_snd).const_smul r₀))
          (fun p => by
            rw [mem_closedBall_zero_iff]
            calc ‖v₀ + r₀ • p.2.1‖ ≤ ‖v₀‖ + ‖r₀ • p.2.1‖ := norm_add_le _ _
              _ = ‖v₀‖ + r₀ * ‖p.2.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
              _ ≤ ‖v₀‖ + r₀ * 1 := by have hu := mem_closedBall_zero_iff.mp p.2.2; nlinarith
              _ ≤ 1 := by linarith))) }
  disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨⟨w, u⟩, rfl⟩; exact ⟨(w, _), rfl⟩)
  locally_injective := fun p => by
    let v_p : ClosedD2 := ⟨v₀ + r₀ • p.2.1, by
      rw [mem_closedBall_zero_iff]
      calc ‖v₀ + r₀ • p.2.1‖ ≤ ‖v₀‖ + ‖r₀ • p.2.1‖ := norm_add_le _ _
        _ = ‖v₀‖ + r₀ * ‖p.2.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
        _ ≤ ‖v₀‖ + r₀ * 1 := by have hu := mem_closedBall_zero_iff.mp p.2.2; nlinarith
        _ ≤ 1 := by linarith⟩
    obtain ⟨U, hU, hU_inj⟩ := g.locally_injective (p.1, v_p)
    let ψ : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (q.1, ⟨v₀ + r₀ • q.2.1, by
      rw [mem_closedBall_zero_iff]
      calc ‖v₀ + r₀ • q.2.1‖ ≤ ‖v₀‖ + ‖r₀ • q.2.1‖ := norm_add_le _ _
        _ = ‖v₀‖ + r₀ * ‖q.2.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
        _ ≤ ‖v₀‖ + r₀ * 1 := by have hu := mem_closedBall_zero_iff.mp q.2.2; nlinarith
        _ ≤ 1 := by linarith⟩)
    have hψ_cont : Continuous ψ := continuous_fst.prodMk
      (Continuous.subtype_mk
        (f := fun q : SphereS2 × ClosedD2 => v₀ + r₀ • q.2.1)
        (continuous_const.add ((continuous_subtype_val.comp continuous_snd).const_smul r₀))
        (fun q => by
          rw [mem_closedBall_zero_iff]
          calc ‖v₀ + r₀ • q.2.1‖ ≤ ‖v₀‖ + ‖r₀ • q.2.1‖ := norm_add_le _ _
            _ = ‖v₀‖ + r₀ * ‖q.2.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
            _ ≤ ‖v₀‖ + r₀ * 1 := by have hu := mem_closedBall_zero_iff.mp q.2.2; nlinarith
            _ ≤ 1 := by linarith))
    refine ⟨ψ ⁻¹' U, hψ_cont.continuousAt.preimage_mem_nhds hU, fun a ha b hb hEq => ?_⟩
    have h1 : ψ a = ψ b := hU_inj ha hb hEq
    have hfst : a.1 = b.1 := by simpa [ψ] using congrArg Prod.fst h1
    have hsnd : v₀ + r₀ • a.2.1 = v₀ + r₀ • b.2.1 := by
      simpa [ψ] using congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
    have h2 : a.2.1 = b.2.1 := smul_right_injective (Euc 2) hr₀.ne' (add_left_cancel hsnd)
    exact Prod.ext hfst (Subtype.ext h2)
  extMap := fun p => g.extMap (p.1, v₀ + r₀ • p.2)
  contMDiffOn_extMap := g.contMDiffOn_extMap.comp
    (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul r₀))).contMDiff.contMDiffOn
    (fun p hp => ⟨hp.1, trivial⟩)
  extMap_eq := fun x u => g.extMap_eq x ⟨v₀ + r₀ • u.1, by
    rw [mem_closedBall_zero_iff]
    calc ‖v₀ + r₀ • u.1‖ ≤ ‖v₀‖ + ‖r₀ • u.1‖ := norm_add_le _ _
      _ = ‖v₀‖ + r₀ * ‖u.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      _ ≤ ‖v₀‖ + r₀ * 1 := by have hu := mem_closedBall_zero_iff.mp u.2; nlinarith
      _ ≤ 1 := by linarith⟩

lemma AnnularCInfFramedSphere.shiftFrame_core_eq_parallelPushoff
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    (g.shiftFrame v₀ r₀ hr₀ hball).core = g.parallelPushoff ⟨v₀, mem_closedBall_zero_iff.mpr (by linarith)⟩ := by
  ext w; change g.framing (w, ⟨v₀ + r₀ • 0, _⟩) = g.framing (w, ⟨v₀, _⟩)
  congr 1; exact Prod.ext rfl (Subtype.ext (by simp))

lemma AnnularCInfFramedSphere.shiftFrame_range_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    Set.range (g.shiftFrame v₀ r₀ hr₀ hball).framing ⊆ Set.range g.framing := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩

lemma AnnularCInfFramedSphere.shiftFrame_framing_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (hg_inj : Function.Injective g.framing)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    Function.Injective (g.shiftFrame v₀ r₀ hr₀ hball).framing := fun a b hEq => by
  have h1 := hg_inj hEq
  have hfst : a.1 = b.1 := by simpa using congrArg Prod.fst h1
  have hsnd : v₀ + r₀ • a.2.1 = v₀ + r₀ • b.2.1 := by
    simpa using congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
  exact Prod.ext hfst (Subtype.ext (smul_right_injective (Euc 2) hr₀.ne' (add_left_cancel hsnd)))

lemma AnnularCInfFramedSphere.shiftFrame_disjoint_of_sep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (hg_inj : Function.Injective g.framing)
    {v₁ v₂ : Euc 2} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁ : ‖v₁‖ + r₁ ≤ 1) (hb₂ : ‖v₂‖ + r₂ ≤ 1) (hsep : r₁ + r₂ < ‖v₁ - v₂‖) :
    Disjoint (Set.range (g.shiftFrame v₁ r₁ hr₁ hb₁).framing)
             (Set.range (g.shiftFrame v₂ r₂ hr₂ hb₂).framing) := by
  rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hEq⟩
  have h1 := hg_inj hEq.symm
  have h2 : v₁ + r₁ • a.2.1 = v₂ + r₂ • b.2.1 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
  have hdiff : v₁ - v₂ = r₂ • b.2.1 - r₁ • a.2.1 := by
    calc v₁ - v₂ = (v₁ + r₁ • a.2.1) - v₂ - r₁ • a.2.1 := by abel
      _ = (v₂ + r₂ • b.2.1) - v₂ - r₁ • a.2.1 := by rw [h2]
      _ = r₂ • b.2.1 - r₁ • a.2.1 := by abel
  have hle : ‖v₁ - v₂‖ ≤ r₁ + r₂ := by
    rw [hdiff]
    calc ‖r₂ • b.2.1 - r₁ • a.2.1‖ ≤ ‖r₂ • b.2.1‖ + ‖r₁ • a.2.1‖ := norm_sub_le _ _
      _ = r₂ * ‖b.2.1‖ + r₁ * ‖a.2.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₂, abs_of_pos hr₁]
      _ ≤ r₂ * 1 + r₁ * 1 := by
          have ha := mem_closedBall_zero_iff.mp a.2.2; have hb := mem_closedBall_zero_iff.mp b.2.2
          nlinarith
      _ = r₁ + r₂ := by ring
  linarith

lemma AnnularCInfFramedSphere.reverseOrientZ_range_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) :
    Set.range g.reverseOrientZ.framing = Set.range g.framing := by
  ext m; constructor
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨(reflectZSphereS2 w, v), rfl⟩
  · rintro ⟨⟨w, v⟩, rfl⟩; refine ⟨(reflectZSphereS2 w, v), ?_⟩
    change g.framing (reflectZSphereS2 (reflectZSphereS2 w), v) = g.framing (w, v)
    exact congrArg g.framing (Prod.ext (reflectZSphereS2.left_inv w) rfl)

lemma AnnularCInfFramedSphere.reverseOrientZ_framing_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (hg_inj : Function.Injective g.framing) :
    Function.Injective g.reverseOrientZ.framing := fun a b hEq => by
  obtain ⟨h1a, h1b⟩ := Prod.mk.inj (hg_inj hEq)
  exact Prod.ext (reflectZSphereS2.injective h1a) h1b

lemma AnnularCInfFramedSphere.reverseOrientZ_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (w : SphereS2) :
    g.reverseOrientZ.core w = g.core (reflectZSphereS2 w) := rfl

lemma AnnularCInfFramedSphere.reverseOrient_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (w : SphereS2) :
    g.reverseOrient.core w = g.core (reflectX0SphereS2 w) := rfl

/-- Local `Euc 2` reflection `(u₀, u₁) ↦ (u₀, -u₁)` and `(u₀, u₁) ↦ (-u₀, u₁)`. -/
private def reflectX1Euc2_a5d : Euc 2 ≃L[ℝ] Euc 2 :=
  ({ toFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
     invFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
     left_inv := fun u => by ext i; fin_cases i <;> simp
     right_inv := fun u => by ext i; fin_cases i <;> simp
     map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
     map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
    Euc 2 ≃ₗ[ℝ] Euc 2).toContinuousLinearEquiv

private def reflectX0Euc2_a5d : Euc 2 ≃L[ℝ] Euc 2 :=
  ({ toFun := fun u => WithLp.toLp 2 ![-u 0, u 1]
     invFun := fun u => WithLp.toLp 2 ![-u 0, u 1]
     left_inv := fun u => by ext i; fin_cases i <;> simp
     right_inv := fun u => by ext i; fin_cases i <;> simp
     map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
     map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
    Euc 2 ≃ₗ[ℝ] Euc 2).toContinuousLinearEquiv

private lemma det_block2x2_right_a5d (M2 : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.det (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 0, M2 0 0, M2 0 1], ![0, 0, M2 1 0, M2 1 1]] : Matrix (Fin 4) (Fin 4) ℝ) =
      M2.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [Matrix.submatrix_apply]

/-- Right-factor smooth reparametrization scales `transverseSign` by `sign(det(fderiv τ y))`. -/
lemma transverseSign_comp_diffeo_right_a5d
    {f₁ f₂ : Euc 2 → Euc4} {τ : Euc 2 → Euc 2} {x y : Euc 2}
    (hf₂ : DifferentiableAt ℝ f₂ (τ y)) (hτ : DifferentiableAt ℝ τ y) :
    transverseSign (rfl : 2 + 2 = 4) f₁ (f₂ ∘ τ) x y =
      (if 0 < LinearMap.det (fderiv ℝ τ y).toLinearMap then 1
       else if LinearMap.det (fderiv ℝ τ y).toLinearMap < 0 then -1 else 0) *
      transverseSign (rfl : 2 + 2 = 4) f₁ f₂ x (τ y) := by
  let pL : Euc4 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 2 = 4)
  let pR : Euc4 →L[ℝ] Euc 2 := projRight (rfl : 2 + 2 = 4)
  let inL : Euc 2 →L[ℝ] Euc4 := inlEuc (rfl : 2 + 2 = 4)
  let inR : Euc 2 →L[ℝ] Euc4 := inrEuc (rfl : 2 + 2 = 4)
  have hpL_inL : ∀ w : Euc 2, pL (inL w) = w := fun w => by ext i; fin_cases i <;> rfl
  have hpL_inR : ∀ w : Euc 2, pL (inR w) = 0 := fun w => by ext i; fin_cases i <;> rfl
  have hpR_inL : ∀ w : Euc 2, pR (inL w) = 0 := fun w => by ext i; fin_cases i <;> rfl
  have hpR_inR : ∀ w : Euc 2, pR (inR w) = w := fun w => by ext i; fin_cases i <;> rfl
  let T4 : Euc4 →L[ℝ] Euc4 := inL.comp pL + inR.comp ((fderiv ℝ τ y).comp pR)
  have htd : transverseDiffMap (rfl : 2 + 2 = 4) f₁ (f₂ ∘ τ) x y =
      (transverseDiffMap (rfl : 2 + 2 = 4) f₁ f₂ x (τ y)).comp T4 := by
    apply ContinuousLinearMap.ext; intro v
    have hfd : fderiv ℝ (f₂ ∘ τ) y = (fderiv ℝ f₂ (τ y)).comp (fderiv ℝ τ y) :=
      (hf₂.hasFDerivAt.comp y hτ.hasFDerivAt).fderiv
    have hL : pL (T4 v) = pL v := by
      change pL (inL (pL v) + inR (fderiv ℝ τ y (pR v))) = pL v
      rw [map_add, hpL_inL, hpL_inR, add_zero]
    have hR : pR (T4 v) = fderiv ℝ τ y (pR v) := by
      change pR (inL (pL v) + inR (fderiv ℝ τ y (pR v))) = fderiv ℝ τ y (pR v)
      rw [map_add, hpR_inL, hpR_inR, zero_add]
    change fderiv ℝ f₁ x (pL v) + fderiv ℝ (f₂ ∘ τ) y (pR v) =
      fderiv ℝ f₁ x (pL (T4 v)) + fderiv ℝ f₂ (τ y) (pR (T4 v))
    rw [hfd, hL, hR]; rfl
  have hT4_det : LinearMap.det T4.toLinearMap = LinearMap.det (fderiv ℝ τ y).toLinearMap := by
    let B4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B4, ← LinearMap.det_toMatrix B2]
    let M2 := LinearMap.toMatrix B2 B2 (fderiv ℝ τ y).toLinearMap
    have hM4 : LinearMap.toMatrix B4 B4 T4.toLinearMap =
        Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, M2 0 0, M2 0 1], ![0, 0, M2 1 0, M2 1 1]] := by
      have hpL_eval : ∀ v : Euc4, pL v 0 = v 0 ∧ pL v 1 = v 1 := fun _ => ⟨rfl, rfl⟩
      have hpR_eval : ∀ v : Euc4, pR v 0 = v 2 ∧ pR v 1 = v 3 := fun _ => ⟨rfl, rfl⟩
      have hpL_b0 : pL (EuclideanSpace.basisFun (Fin 4) ℝ 0) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
        refine PiLp.ext fun k => ?_; match k with
        | 0 => rw [(hpL_eval _).1]; simp [EuclideanSpace.basisFun_apply]
        | 1 => rw [(hpL_eval _).2]; simp [EuclideanSpace.basisFun_apply]
      have hpL_b1 : pL (EuclideanSpace.basisFun (Fin 4) ℝ 1) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
        refine PiLp.ext fun k => ?_; match k with
        | 0 => rw [(hpL_eval _).1]; simp [EuclideanSpace.basisFun_apply]
        | 1 => rw [(hpL_eval _).2]; simp [EuclideanSpace.basisFun_apply]
      have hpL_b2 : pL (EuclideanSpace.basisFun (Fin 4) ℝ 2) = 0 := by
        refine PiLp.ext fun k => ?_; match k with
        | 0 => rw [(hpL_eval _).1]; simp [EuclideanSpace.basisFun_apply]
        | 1 => rw [(hpL_eval _).2]; simp [EuclideanSpace.basisFun_apply]
      have hpL_b3 : pL (EuclideanSpace.basisFun (Fin 4) ℝ 3) = 0 := by
        refine PiLp.ext fun k => ?_; match k with
        | 0 => rw [(hpL_eval _).1]; simp [EuclideanSpace.basisFun_apply]
        | 1 => rw [(hpL_eval _).2]; simp [EuclideanSpace.basisFun_apply]
      have hpR_b0 : pR (EuclideanSpace.basisFun (Fin 4) ℝ 0) = 0 := by
        refine PiLp.ext fun k => ?_; match k with
        | 0 => rw [(hpR_eval _).1]; simp [EuclideanSpace.basisFun_apply]
        | 1 => rw [(hpR_eval _).2]; simp [EuclideanSpace.basisFun_apply]
      have hpR_b1 : pR (EuclideanSpace.basisFun (Fin 4) ℝ 1) = 0 := by
        refine PiLp.ext fun k => ?_; match k with
        | 0 => rw [(hpR_eval _).1]; simp [EuclideanSpace.basisFun_apply]
        | 1 => rw [(hpR_eval _).2]; simp [EuclideanSpace.basisFun_apply]
      have hpR_b2 : pR (EuclideanSpace.basisFun (Fin 4) ℝ 2) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
        refine PiLp.ext fun k => ?_; match k with
        | 0 => rw [(hpR_eval _).1]; simp [EuclideanSpace.basisFun_apply]
        | 1 => rw [(hpR_eval _).2]; simp [EuclideanSpace.basisFun_apply]
      have hpR_b3 : pR (EuclideanSpace.basisFun (Fin 4) ℝ 3) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
        refine PiLp.ext fun k => ?_; match k with
        | 0 => rw [(hpR_eval _).1]; simp [EuclideanSpace.basisFun_apply]
        | 1 => rw [(hpR_eval _).2]; simp [EuclideanSpace.basisFun_apply]
      have hinL_i : ∀ w : Euc 2, inL w 0 = w 0 ∧ inL w 1 = w 1 ∧ inL w 2 = 0 ∧ inL w 3 = 0 := fun _ => ⟨rfl, rfl, rfl, rfl⟩
      have hinR_i : ∀ w : Euc 2, inR w 0 = 0 ∧ inR w 1 = 0 ∧ inR w 2 = w 0 ∧ inR w 3 = w 1 := fun _ => ⟨rfl, rfl, rfl, rfl⟩
      ext i j
      have hrepr4 : ∀ v : Euc4, B4.repr v i = v i := fun v => by
        simp [B4, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      have hrepr2 : ∀ (v : Euc 2) (k : Fin 2), B2.repr v k = v k := fun v k => by
        simp [B2, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      rw [LinearMap.toMatrix_apply, hrepr4]
      change (inL (pL (EuclideanSpace.basisFun (Fin 4) ℝ j)) +
        inR (fderiv ℝ τ y (pR (EuclideanSpace.basisFun (Fin 4) ℝ j)))) i = _
      match j with
      | 0 =>
        rw [hpL_b0, hpR_b0, map_zero (fderiv ℝ τ y), map_zero inR, add_zero]
        match i with
        | 0 => simp [(hinL_i _).1, EuclideanSpace.basisFun_apply]
        | 1 => simp [(hinL_i _).2.1, EuclideanSpace.basisFun_apply]
        | 2 => simp [(hinL_i _).2.2.1]
        | 3 => simp [(hinL_i _).2.2.2]
      | 1 =>
        rw [hpL_b1, hpR_b1, map_zero (fderiv ℝ τ y), map_zero inR, add_zero]
        match i with
        | 0 => simp [(hinL_i _).1, EuclideanSpace.basisFun_apply]
        | 1 => simp [(hinL_i _).2.1, EuclideanSpace.basisFun_apply]
        | 2 => simp [(hinL_i _).2.2.1]
        | 3 => simp [(hinL_i _).2.2.2]
      | 2 =>
        rw [hpL_b2, hpR_b2, map_zero inL, zero_add]
        match i with
        | 0 => simp [(hinR_i _).1]
        | 1 => simp [(hinR_i _).2.1]
        | 2 => simp [M2, LinearMap.toMatrix_apply, hrepr2, (hinR_i _).2.2.1, B2]
        | 3 => simp [M2, LinearMap.toMatrix_apply, hrepr2, (hinR_i _).2.2.2, B2]
      | 3 =>
        rw [hpL_b3, hpR_b3, map_zero inL, zero_add]
        match i with
        | 0 => simp [(hinR_i _).1]
        | 1 => simp [(hinR_i _).2.1]
        | 2 => simp [M2, LinearMap.toMatrix_apply, hrepr2, (hinR_i _).2.2.1, B2]
        | 3 => simp [M2, LinearMap.toMatrix_apply, hrepr2, (hinR_i _).2.2.2, B2]
    rw [hM4, det_block2x2_right_a5d]
  unfold transverseSign
  rw [htd]
  change (if 0 < LinearMap.det ((transverseDiffMap _ _ _ _ _).toLinearMap.comp T4.toLinearMap) then 1
    else if LinearMap.det ((transverseDiffMap _ _ _ _ _).toLinearMap.comp T4.toLinearMap) < 0 then -1 else 0) = _
  rw [LinearMap.det_comp, hT4_det]
  set d := LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) f₁ f₂ x (τ y)).toLinearMap
  set t := LinearMap.det (fderiv ℝ τ y).toLinearMap
  rcases lt_trichotomy d 0 with hd | hd | hd <;> rcases lt_trichotomy t 0 with ht | ht | ht
  · have h : 0 < d * t := mul_pos_of_neg_of_neg hd ht; simp [h, hd, ht, not_lt.mpr hd.le, not_lt.mpr ht.le]
  · simp [ht]
  · have h : d * t < 0 := mul_neg_of_neg_of_pos hd ht; simp [h, hd, ht, not_lt.mpr h.le, not_lt.mpr hd.le]
  · simp [hd]
  · simp [hd]
  · simp [hd]
  · have h : d * t < 0 := mul_neg_of_pos_of_neg hd ht; simp [h, hd, ht, not_lt.mpr h.le, not_lt.mpr ht.le]
  · simp [ht]
  · have h : 0 < d * t := mul_pos hd ht; simp [h, hd, ht]

/-- Stereographic transition involution `v ↦ (v₀ / r, -v₁ / r)` (`r = v₀² + v₁²`). -/
private def invStereo2_a5d (v : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![v 0 / (v 0 ^ 2 + v 1 ^ 2), -v 1 / (v 0 ^ 2 + v 1 ^ 2)]

private lemma invStereo2_a5d_props (v : Euc 2) (hv : v 0 ^ 2 + v 1 ^ 2 ≠ 0) :
    DifferentiableAt ℝ invStereo2_a5d v ∧
    0 < LinearMap.det (fderiv ℝ invStereo2_a5d v).toLinearMap ∧
    invStereo2_a5d (invStereo2_a5d v) = v ∧
    sphereS2HemisphereMinusOriented (invStereo2_a5d v) = sphereS2HemispherePlus v ∧
    sphereS2HemispherePlus (invStereo2_a5d v) = sphereS2HemisphereMinusOriented v := by
  have hp0 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0) v := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 1) v := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0 ^ 2 + x 1 ^ 2) v := (hp0.pow 2).add (hp1.pow 2)
  have h0 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0 / (x 0 ^ 2 + x 1 ^ 2)) v := hp0.div hr hv
  have h1 : ContDiffAt ℝ ∞ (fun x : Euc 2 => -x 1 / (x 0 ^ 2 + x 1 ^ 2)) v := hp1.neg.div hr hv
  have hcd : ContDiffAt ℝ ∞ invStereo2_a5d v :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp v
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact h0; exact h1)
  have hdet : 0 < LinearMap.det (fderiv ℝ invStereo2_a5d v).toLinearMap := by
    set r := v 0 ^ 2 + v 1 ^ 2
    let L_inv : Euc 2 →L[ℝ] Euc 2 :=
      ({ toFun := fun w => WithLp.toLp 2 ![
          ((v 1 ^ 2 - v 0 ^ 2) / r ^ 2) * w 0 + (-(2 * v 0 * v 1) / r ^ 2) * w 1,
          ((2 * v 0 * v 1) / r ^ 2) * w 0 + ((v 1 ^ 2 - v 0 ^ 2) / r ^ 2) * w 1]
         map_add' := fun a b => by ext i; fin_cases i <;> (simp; ring)
         map_smul' := fun c a => by ext i; fin_cases i <;> (simp; ring) } : Euc 2 →ₗ[ℝ] Euc 2).toContinuousLinearMap
    have hL : HasFDerivAt invStereo2_a5d L_inv v := by
      have hdr : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2 + x 1 ^ 2)
          ((2 * v 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
           (2 * v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) v := by
        have hsq0 : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2)
            ((2 * v 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := v)).pow 2).congr_fderiv
            (by apply ContinuousLinearMap.ext; intro w; simp)
        have hsq1 : HasFDerivAt (fun x : Euc 2 => x 1 ^ 2)
            ((2 * v 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := v)).pow 2).congr_fderiv
            (by apply ContinuousLinearMap.ext; intro w; simp)
        exact hsq0.add hsq1
      have hinv_r : HasFDerivAt (fun x : Euc 2 => (x 0 ^ 2 + x 1 ^ 2)⁻¹)
          ((-(r ^ 2)⁻¹) • ((2 * v 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
            (2 * v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) v :=
        (hasFDerivAt_inv hv).comp v hdr |>.congr_fderiv (by
          apply ContinuousLinearMap.ext; intro w; simp [r]; ring)
      have hd0 : HasFDerivAt (fun x : Euc 2 => x 0 / (x 0 ^ 2 + x 1 ^ 2))
          ((((v 1 ^ 2 - v 0 ^ 2) / r ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
           ((-(2 * v 0 * v 1) / r ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) v := by
        have hm := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := v)).mul hinv_r
        have hEq : (fun x : Euc 2 => x 0 / (x 0 ^ 2 + x 1 ^ 2)) = fun x => x 0 * (x 0 ^ 2 + x 1 ^ 2)⁻¹ := by
          funext x; rw [div_eq_mul_inv]
        rw [hEq]
        refine hm.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w
        change v 0 * ((-(r ^ 2)⁻¹) * ((2 * v 0) * w 0 + (2 * v 1) * w 1)) + (v 0 ^ 2 + v 1 ^ 2)⁻¹ * w 0 =
          ((v 1 ^ 2 - v 0 ^ 2) / r ^ 2) * w 0 + (-(2 * v 0 * v 1) / r ^ 2) * w 1
        dsimp only [r]; field_simp [hv]; ring
      have hd1 : HasFDerivAt (fun x : Euc 2 => -x 1 / (x 0 ^ 2 + x 1 ^ 2))
          ((((2 * v 0 * v 1) / r ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
           (((v 1 ^ 2 - v 0 ^ 2) / r ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) v := by
        have hm := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := v)).neg).mul hinv_r
        have hEq : (fun x : Euc 2 => -x 1 / (x 0 ^ 2 + x 1 ^ 2)) = fun x => (-x 1) * (x 0 ^ 2 + x 1 ^ 2)⁻¹ := by
          funext x; rw [div_eq_mul_inv]
        rw [hEq]
        refine hm.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro w
        change (-v 1) * ((-(r ^ 2)⁻¹) * ((2 * v 0) * w 0 + (2 * v 1) * w 1)) + (v 0 ^ 2 + v 1 ^ 2)⁻¹ * (-w 1) =
          ((2 * v 0 * v 1) / r ^ 2) * w 0 + ((v 1 ^ 2 - v 0 ^ 2) / r ^ 2) * w 1
        dsimp only [r]; field_simp [hv]; ring
      have hpi : HasFDerivAt (fun x : Euc 2 => ![x 0 / (x 0 ^ 2 + x 1 ^ 2), -x 1 / (x 0 ^ 2 + x 1 ^ 2)])
          (ContinuousLinearMap.pi fun i : Fin 2 => match i with
            | 0 => ((((v 1 ^ 2 - v 0 ^ 2) / r ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
                    ((-(2 * v 0 * v 1) / r ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
            | 1 => ((((2 * v 0 * v 1) / r ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
                    (((v 1 ^ 2 - v 0 ^ 2) / r ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) v :=
        hasFDerivAt_pi.mpr fun i => by fin_cases i; exact hd0; exact hd1
      exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp v hpi).congr_fderiv (by
        apply ContinuousLinearMap.ext; intro w; ext i; fin_cases i <;> rfl)
    rw [hL.fderiv]
    let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B2, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix B2 B2 L_inv.toLinearMap 0 0 = (v 1 ^ 2 - v 0 ^ 2) / r ^ 2 := by
      simp [LinearMap.toMatrix_apply, B2, L_inv, EuclideanSpace.basisFun_apply]
    have h01 : LinearMap.toMatrix B2 B2 L_inv.toLinearMap 0 1 = -(2 * v 0 * v 1) / r ^ 2 := by
      simp [LinearMap.toMatrix_apply, B2, L_inv, EuclideanSpace.basisFun_apply]
    have h10 : LinearMap.toMatrix B2 B2 L_inv.toLinearMap 1 0 = (2 * v 0 * v 1) / r ^ 2 := by
      simp [LinearMap.toMatrix_apply, B2, L_inv, EuclideanSpace.basisFun_apply]
    have h11 : LinearMap.toMatrix B2 B2 L_inv.toLinearMap 1 1 = (v 1 ^ 2 - v 0 ^ 2) / r ^ 2 := by
      simp [LinearMap.toMatrix_apply, B2, L_inv, EuclideanSpace.basisFun_apply]
    rw [h00, h01, h10, h11]
    have hval : ((v 1 ^ 2 - v 0 ^ 2) / r ^ 2) * ((v 1 ^ 2 - v 0 ^ 2) / r ^ 2) -
        (-(2 * v 0 * v 1) / r ^ 2) * ((2 * v 0 * v 1) / r ^ 2) = 1 / r ^ 2 := by
      field_simp [hv]; dsimp only [r]; ring
    rw [hval]; positivity
  have hden : (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 = 1 / (v 0 ^ 2 + v 1 ^ 2) := by
    field_simp [hv]
  have hinvol : invStereo2_a5d (invStereo2_a5d v) = v := by
    ext i; fin_cases i
    · change (v 0 / (v 0 ^ 2 + v 1 ^ 2)) / ((v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2) = v 0
      rw [hden]; field_simp [hv]
    · change -(-v 1 / (v 0 ^ 2 + v 1 ^ 2)) / ((v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2) = v 1
      rw [hden]; field_simp [hv]
  have hst : 0 < stereoDenom v := stereoDenom_pos v
  have hhem1 : sphereS2HemisphereMinusOriented (invStereo2_a5d v) = sphereS2HemispherePlus v := by
    have hden' : (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2 = 1 / (v 0 ^ 2 + v 1 ^ 2) := by
      field_simp [hv]
    ext i; fin_cases i
    · change 2 * (v 0 / (v 0 ^ 2 + v 1 ^ 2)) /
        (1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2) =
        2 * v 0 / (1 + v 0 ^ 2 + v 1 ^ 2)
      rw [show 1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2 =
        1 + ((v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2) by ring, hden']
      field_simp [hv, hst.ne']; ring
    · change 2 * (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) /
        (1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2) =
        2 * v 1 / (1 + v 0 ^ 2 + v 1 ^ 2)
      rw [show 1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2 =
        1 + ((v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2) by ring, hden']
      field_simp [hv, hst.ne']; ring
    · change ((v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2 - 1) /
        (1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2) =
        (1 - v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2)
      rw [show 1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2 =
        1 + ((v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-(-v 1 / (v 0 ^ 2 + v 1 ^ 2))) ^ 2) by ring, hden']
      field_simp [hv, hst.ne']; ring
  have hhem2 : sphereS2HemispherePlus (invStereo2_a5d v) = sphereS2HemisphereMinusOriented v := by
    have hpos : (1 : ℝ) + v 0 ^ 2 + (-v 1) ^ 2 ≠ 0 := by positivity
    ext i; fin_cases i
    · change 2 * (v 0 / (v 0 ^ 2 + v 1 ^ 2)) /
        (1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2) =
        2 * v 0 / (1 + v 0 ^ 2 + (-v 1) ^ 2)
      rw [show 1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 =
        1 + ((v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2) by ring, hden]
      field_simp [hv, hpos]; ring
    · change 2 * (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) /
        (1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2) =
        2 * (-v 1) / (1 + v 0 ^ 2 + (-v 1) ^ 2)
      rw [show 1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 =
        1 + ((v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2) by ring, hden]
      field_simp [hv, hpos]; ring
    · change (1 - (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 - (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2) /
        (1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2) =
        (v 0 ^ 2 + (-v 1) ^ 2 - 1) / (1 + v 0 ^ 2 + (-v 1) ^ 2)
      rw [show 1 + (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 =
        1 + ((v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2) by ring,
        show 1 - (v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 - (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 =
        1 - ((v 0 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2 + (-v 1 / (v 0 ^ 2 + v 1 ^ 2)) ^ 2) by ring, hden]
      field_simp [hv, hpos]; ring
  exact ⟨hcd.differentiableAt (by simp), hdet, hinvol, hhem1, hhem2⟩

/-- **Hemisphere Chart Invariance for `AnnularCInfFramedSphere` (`manifoldTransverseSign4D_annular_invariant_right`)**:
If `sphereLocalParam4D y₀ u = y.1`, then `manifoldTransverseSign4D` with `annularSphereLocalCoreMap4D g y₀` at `u`
equals `manifoldTransverseSign4D` with `annularSphereLocalCoreMap4D g y` at `sphereLocalCoord4D y`! -/
theorem manifoldTransverseSign4D_annular_invariant_right
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (g : AnnularCInfFramedSphere M K)
    {α : Euc 2 → M} {a : Euc 2} {y₀ y : SphereS2} {u : Euc 2}
    (hy : sphereLocalParam4D y₀ u = y.1) :
    manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g y₀) a u =
      manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g y) a (sphereLocalCoord4D y) := by
  dsimp only [manifoldTransverseSign4D]
  congr 1
  let e := chartAt Euc4 (α a)
  by_cases hsame : (0 ≤ y₀.1 2 ↔ 0 ≤ y.1 2)
  · have hmap : annularSphereLocalCoreMap4D g y₀ = annularSphereLocalCoreMap4D g y := by
      funext v; simp [annularSphereLocalCoreMap4D, annularLocalCoreMap4D, sphereLocalParam4D, hsame]
    have hu_eq : u = sphereLocalCoord4D y := by
      by_cases hy0 : 0 ≤ y₀.1 2
      · have hy1 : 0 ≤ y.1 2 := hsame.mp hy0
        have hhy : sphereS2HemispherePlus u = y.1 := by simpa [sphereLocalParam4D, hy0] using hy
        have hst : 0 < stereoDenom u := stereoDenom_pos u
        have h1y2 : 1 + y.1 2 = 2 / stereoDenom u := by
          rw [← hhy]; simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp [hst.ne']; ring
        refine PiLp.ext fun j => ?_; match j with
        | 0 =>
          simp only [sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          rw [h1y2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          field_simp [hst.ne']
        | 1 =>
          simp only [sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [h1y2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [hst.ne']
      · have hy1 : ¬ (0 ≤ y.1 2) := fun h => hy0 (hsame.mpr h)
        have hhy : sphereS2HemisphereMinusOriented u = y.1 := by simpa [sphereLocalParam4D, hy0] using hy
        have hst : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := stereoDenom_pos _
        have h1y2 : 1 - y.1 2 = 2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
          rw [← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
            WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hst.ne']; ring
        refine PiLp.ext fun j => ?_; match j with
        | 0 =>
          simp only [sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          rw [h1y2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
            WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hst.ne']
        | 1 =>
          simp only [sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one]
          rw [h1y2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
            WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hst.ne']
    rw [hmap, hu_eq]
  · have hdiff_both : ∀ {f : Euc 2 → Euc4} {τ : Euc 2 → Euc 2} {x₀ : Euc 2},
        (∃ τinv : Euc 2 → Euc 2, DifferentiableAt ℝ τ x₀ ∧ DifferentiableAt ℝ τinv (τ x₀) ∧
          (τinv ∘ τ =ᶠ[𝓝 x₀] id) ∧ (τ ∘ τinv =ᶠ[𝓝 (τ x₀)] id) ∧
          0 < LinearMap.det (fderiv ℝ τ x₀).toLinearMap) →
        transverseSign (rfl : 2 + 2 = 4) (e ∘ α) (f ∘ τ) a x₀ =
          transverseSign (rfl : 2 + 2 = 4) (e ∘ α) f a (τ x₀) := by
      intro f τ x₀ ⟨τinv, hτd, hτid, hlr, hrl, hdet⟩
      by_cases hf : DifferentiableAt ℝ f (τ x₀)
      · rw [transverseSign_comp_diffeo_right_a5d hf hτd, ite_eq_left hdet, one_mul]
      · have hnot : ¬ DifferentiableAt ℝ (f ∘ τ) x₀ := fun hcomp => hf (by
          have h1 : DifferentiableAt ℝ ((f ∘ τ) ∘ τinv) (τ x₀) := by
            have hmem : τinv (τ x₀) = x₀ := hlr.self_of_nhds
            exact (hmem.symm ▸ hcomp).comp (τ x₀) hτid
          have hev : (f ∘ τ) ∘ τinv =ᶠ[𝓝 (τ x₀)] f := hrl.mono fun z hz => congrArg f hz
          exact h1.congr_of_eventuallyEq hev.symm)
        have h0_1 : fderiv ℝ (f ∘ τ) x₀ = 0 := fderiv_zero_of_not_differentiableAt hnot
        have h0_2 : fderiv ℝ f (τ x₀) = 0 := fderiv_zero_of_not_differentiableAt hf
        unfold transverseSign transverseDiffMap
        rw [h0_1, h0_2]
    have hopen_nz : IsOpen {v : Euc 2 | v 0 ^ 2 + v 1 ^ 2 ≠ 0} :=
      isOpen_ne.preimage (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2))
    by_cases hy0 : 0 ≤ y₀.1 2
    · have hy1 : ¬ (0 ≤ y.1 2) := fun h => hsame ⟨fun _ => h, fun _ => hy0⟩
      have hhy : sphereS2HemispherePlus u = y.1 := by simpa [sphereLocalParam4D, hy0] using hy
      have hu_ne : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
        intro h0
        have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        have hy2 : y.1 2 = 1 := by rw [← hhy]; simp [sphereS2HemispherePlus, stereoDenom, hu0, hu1]
        linarith
      have hinv_eq : invStereo2_a5d u = sphereLocalCoord4D y := by
        have hst : 0 < stereoDenom u := stereoDenom_pos u
        have h1y2 : 1 - y.1 2 = 2 * (u 0 ^ 2 + u 1 ^ 2) / stereoDenom u := by
          rw [← hhy]; simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp [hst.ne']; ring
        refine PiLp.ext fun j => ?_; match j with
        | 0 =>
          simp only [invStereo2_a5d, sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          rw [h1y2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          field_simp [hu_ne, hst.ne']
        | 1 =>
          simp only [invStereo2_a5d, sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [h1y2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [hu_ne, hst.ne']
      have hinv_ne : invStereo2_a5d u 0 ^ 2 + invStereo2_a5d u 1 ^ 2 ≠ 0 := by
        change (u 0 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 + (-u 1 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 ≠ 0
        rw [show (u 0 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 + (-u 1 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 = 1 / (u 0 ^ 2 + u 1 ^ 2) by field_simp [hu_ne]]
        exact one_div_ne_zero hu_ne
      have hev : (e ∘ annularSphereLocalCoreMap4D g y₀) =ᶠ[𝓝 u] ((e ∘ annularSphereLocalCoreMap4D g y) ∘ invStereo2_a5d) := by
        filter_upwards [hopen_nz.mem_nhds hu_ne] with v hv
        change e (g.extMap (sphereLocalParam4D y₀ v, 0)) = e (g.extMap (sphereLocalParam4D y (invStereo2_a5d v), 0))
        simp only [sphereLocalParam4D, hy0, hy1, ↓reduceIte, (invStereo2_a5d_props v hv).2.2.2.1]
      have hts_eq : transverseSign (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ annularSphereLocalCoreMap4D g y₀) a u =
          transverseSign (rfl : 2 + 2 = 4) (e ∘ α) ((e ∘ annularSphereLocalCoreMap4D g y) ∘ invStereo2_a5d) a u := by
        unfold transverseSign transverseDiffMap; rw [hev.fderiv_eq]
      rw [hts_eq, ← hinv_eq]
      exact hdiff_both ⟨invStereo2_a5d, (invStereo2_a5d_props u hu_ne).1, (invStereo2_a5d_props (invStereo2_a5d u) hinv_ne).1,
        Filter.eventually_of_mem (hopen_nz.mem_nhds hu_ne) (fun v hv => (invStereo2_a5d_props v hv).2.2.1),
        Filter.eventually_of_mem (hopen_nz.mem_nhds hinv_ne) (fun v hv => (invStereo2_a5d_props v hv).2.2.1),
        (invStereo2_a5d_props u hu_ne).2.1⟩
    · have hy1 : 0 ≤ y.1 2 := by by_contra h; exact hsame ⟨fun h' => False.elim (hy0 h'), fun h' => False.elim (h h')⟩
      have hhy : sphereS2HemisphereMinusOriented u = y.1 := by simpa [sphereLocalParam4D, hy0] using hy
      have hu_ne : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
        intro h0
        have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        have hy2 : y.1 2 = -1 := by
          rw [← hhy]; simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom, hu0, hu1]
        linarith
      have hinv_eq : invStereo2_a5d u = sphereLocalCoord4D y := by
        have hst : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := stereoDenom_pos _
        have h1y2 : 1 + y.1 2 = 2 * (u 0 ^ 2 + u 1 ^ 2) / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
          rw [← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
            WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hst.ne']; ring
        refine PiLp.ext fun j => ?_; match j with
        | 0 =>
          simp only [invStereo2_a5d, sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          rw [h1y2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
            WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hu_ne, hst.ne']
        | 1 =>
          simp only [invStereo2_a5d, sphereLocalCoord4D, hy1, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one]
          rw [h1y2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
            WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hu_ne, hst.ne']
      have hinv_ne : invStereo2_a5d u 0 ^ 2 + invStereo2_a5d u 1 ^ 2 ≠ 0 := by
        change (u 0 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 + (-u 1 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 ≠ 0
        rw [show (u 0 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 + (-u 1 / (u 0 ^ 2 + u 1 ^ 2)) ^ 2 = 1 / (u 0 ^ 2 + u 1 ^ 2) by field_simp [hu_ne]]
        exact one_div_ne_zero hu_ne
      have hev : (e ∘ annularSphereLocalCoreMap4D g y₀) =ᶠ[𝓝 u] ((e ∘ annularSphereLocalCoreMap4D g y) ∘ invStereo2_a5d) := by
        filter_upwards [hopen_nz.mem_nhds hu_ne] with v hv
        change e (g.extMap (sphereLocalParam4D y₀ v, 0)) = e (g.extMap (sphereLocalParam4D y (invStereo2_a5d v), 0))
        simp only [sphereLocalParam4D, hy0, hy1, ↓reduceIte, (invStereo2_a5d_props v hv).2.2.2.2]
      have hts_eq : transverseSign (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ annularSphereLocalCoreMap4D g y₀) a u =
          transverseSign (rfl : 2 + 2 = 4) (e ∘ α) ((e ∘ annularSphereLocalCoreMap4D g y) ∘ invStereo2_a5d) a u := by
        unfold transverseSign transverseDiffMap; rw [hev.fderiv_eq]
      rw [hts_eq, ← hinv_eq]
      exact hdiff_both ⟨invStereo2_a5d, (invStereo2_a5d_props u hu_ne).1, (invStereo2_a5d_props (invStereo2_a5d u) hinv_ne).1,
        Filter.eventually_of_mem (hopen_nz.mem_nhds hu_ne) (fun v hv => (invStereo2_a5d_props v hv).2.2.1),
        Filter.eventually_of_mem (hopen_nz.mem_nhds hinv_ne) (fun v hv => (invStereo2_a5d_props v hv).2.2.1),
        (invStereo2_a5d_props u hu_ne).2.1⟩

/-- **Exact Orientation-Reversal Sign Flip for `AnnularCInfFramedSphere.reverseOrientZ`**:
`manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g.reverseOrientZ w) a (sphereLocalCoord4D w)`
equals `- manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g (reflectZSphereS2 w)) a (sphereLocalCoord4D (reflectZSphereS2 w))`! -/
theorem manifoldTransverseSign4D_annular_reverseOrientZ_right
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (g : AnnularCInfFramedSphere M K)
    {α : Euc 2 → M} {a : Euc 2} (w : SphereS2) (hpt : α a = g.reverseOrientZ.core w) :
    manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g.reverseOrientZ w) a (sphereLocalCoord4D w) =
      - manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g (reflectZSphereS2 w))
          a (sphereLocalCoord4D (reflectZSphereS2 w)) := by
  -- Key identity: `reflectZEuc3CLE (sphereLocalParam4D w u) = sphereLocalParam4D y_opp (reflectX1Euc2_a5d u)`
  -- where `y_opp` lies in the opposite hemisphere to `w`!
  let y_opp : SphereS2 := if 0 ≤ w.1 2 then southPoleS2 else northPoleS2
  have hrel : ∀ u : Euc 2,
      reflectZEuc3CLE (sphereLocalParam4D w u) = sphereLocalParam4D y_opp (reflectX1Euc2_a5d u) := fun u => by
    by_cases hw : 0 ≤ w.1 2
    · have hy : ¬ (0 ≤ y_opp.1 2) := by simp [y_opp, hw, southPoleS2]
      ext i; fin_cases i <;>
        (simp [sphereLocalParam4D, hw, hy, reflectZEuc3CLE, reflectX1Euc2_a5d,
          sphereS2HemispherePlus, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; try ring)
    · have hy : 0 ≤ y_opp.1 2 := by simp [y_opp, hw, northPoleS2]
      ext i; fin_cases i <;>
        (simp [sphereLocalParam4D, hw, hy, reflectZEuc3CLE, reflectX1Euc2_a5d,
          sphereS2HemispherePlus, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; try ring)
  have hy_hit : sphereLocalParam4D y_opp (reflectX1Euc2_a5d (sphereLocalCoord4D w)) = (reflectZSphereS2 w).1 := by
    rw [← hrel, sphereLocalParam4D_apply_coord]; rfl
  rw [← manifoldTransverseSign4D_annular_invariant_right orient g hy_hit]
  dsimp only [manifoldTransverseSign4D]
  rw [← mul_neg]
  congr 1
  let e := chartAt Euc4 (α a)
  have hfun : (e ∘ annularSphereLocalCoreMap4D g.reverseOrientZ w) =
      (e ∘ annularSphereLocalCoreMap4D g y_opp) ∘ reflectX1Euc2_a5d := by
    funext u
    change e (g.extMap (reflectZEuc3CLE (sphereLocalParam4D w u), 0)) =
      e (g.extMap (sphereLocalParam4D y_opp (reflectX1Euc2_a5d u), 0))
    rw [hrel u]
  have hf2_diff : DifferentiableAt ℝ (e ∘ annularSphereLocalCoreMap4D g y_opp)
      (reflectX1Euc2_a5d (sphereLocalCoord4D w)) := by
    have hval : annularSphereLocalCoreMap4D g y_opp (reflectX1Euc2_a5d (sphereLocalCoord4D w)) = α a := by
      rw [hpt]
      change g.extMap (sphereLocalParam4D y_opp (reflectX1Euc2_a5d (sphereLocalCoord4D w)), 0) =
        g.core (reflectZSphereS2 w)
      rw [hy_hit]; exact g.extMap_eq (reflectZSphereS2 w) ⟨0, mem_closedBall_self zero_le_one⟩
    have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (annularSphereLocalCoreMap4D g y_opp)
        (reflectX1Euc2_a5d (sphereLocalCoord4D w)) := (contMDiff_annularSphereLocalCoreMap4D g y_opp).contMDiffAt
    have he_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e
        (annularSphereLocalCoreMap4D g y_opp (reflectX1Euc2_a5d (sphereLocalCoord4D w))) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := α a)).contMDiffAt
        (e.open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 (α a)))
    exact (contMDiffAt_iff_contDiffAt.mp (he_md.comp _ hmd)).differentiableAt (by simp)
  have hdet_ref : LinearMap.det (fderiv ℝ reflectX1Euc2_a5d (sphereLocalCoord4D w)).toLinearMap = -1 := by
    rw [reflectX1Euc2_a5d.hasFDerivAt.fderiv]
    let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B2, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, B2, reflectX1Euc2_a5d, EuclideanSpace.basisFun_apply]
  rw [hfun, transverseSign_comp_diffeo_right_a5d hf2_diff reflectX1Euc2_a5d.differentiableAt, hdet_ref]
  norm_num; rfl

/-- **Exact Orientation-Reversal Sign Flip for `AnnularCInfFramedSphere.reverseOrient` (`x₀ ↦ -x₀`)**. -/
theorem manifoldTransverseSign4D_annular_reverseOrient_right
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (g : AnnularCInfFramedSphere M K)
    {α : Euc 2 → M} {a : Euc 2} (w : SphereS2) (hpt : α a = g.reverseOrient.core w) :
    manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g.reverseOrient w) a (sphereLocalCoord4D w) =
      - manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g (reflectX0SphereS2 w))
          a (sphereLocalCoord4D (reflectX0SphereS2 w)) := by
  have hrel : ∀ u : Euc 2,
      reflectX0Euc3CLE (sphereLocalParam4D w u) = sphereLocalParam4D (reflectX0SphereS2 w) (reflectX0Euc2_a5d u) := fun u => by
    have h2 : (reflectX0SphereS2 w).1 2 = w.1 2 := rfl
    by_cases hw : 0 ≤ w.1 2
    · ext i; fin_cases i <;>
        (simp [sphereLocalParam4D, hw, h2, reflectX0Euc3CLE, reflectX0Euc2_a5d,
          sphereS2HemispherePlus, stereoDenom]; try ring)
    · ext i; fin_cases i <;>
        (simp [sphereLocalParam4D, hw, h2, reflectX0Euc3CLE, reflectX0Euc2_a5d,
          sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; try ring)
  have hcoord : reflectX0Euc2_a5d (sphereLocalCoord4D w) = sphereLocalCoord4D (reflectX0SphereS2 w) := by
    by_cases hw : 0 ≤ w.1 2 <;> (ext i; fin_cases i <;>
      (simp [sphereLocalCoord4D, hw, reflectX0Euc2_a5d, reflectX0SphereS2, reflectX0Euc3CLE]; try ring))
  dsimp only [manifoldTransverseSign4D]
  rw [← mul_neg]
  congr 1
  let e := chartAt Euc4 (α a)
  have hfun : (e ∘ annularSphereLocalCoreMap4D g.reverseOrient w) =
      (e ∘ annularSphereLocalCoreMap4D g (reflectX0SphereS2 w)) ∘ reflectX0Euc2_a5d := by
    funext u
    change e (g.extMap (reflectX0Euc3CLE (sphereLocalParam4D w u), 0)) =
      e (g.extMap (sphereLocalParam4D (reflectX0SphereS2 w) (reflectX0Euc2_a5d u), 0))
    rw [hrel u]
  have hf2_diff : DifferentiableAt ℝ (e ∘ annularSphereLocalCoreMap4D g (reflectX0SphereS2 w))
      (reflectX0Euc2_a5d (sphereLocalCoord4D w)) := by
    rw [hcoord]
    have hval : annularSphereLocalCoreMap4D g (reflectX0SphereS2 w) (sphereLocalCoord4D (reflectX0SphereS2 w)) = α a := by
      rw [hpt, annularSphereLocalCoreMap4D_apply_coord]; rfl
    have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (annularSphereLocalCoreMap4D g (reflectX0SphereS2 w)) (sphereLocalCoord4D (reflectX0SphereS2 w)) :=
      (contMDiff_annularSphereLocalCoreMap4D g _).contMDiffAt
    have he_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e
        (annularSphereLocalCoreMap4D g (reflectX0SphereS2 w) (sphereLocalCoord4D (reflectX0SphereS2 w))) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := α a)).contMDiffAt
        (e.open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 (α a)))
    exact (contMDiffAt_iff_contDiffAt.mp (he_md.comp _ hmd)).differentiableAt (by simp)
  have hdet_ref : LinearMap.det (fderiv ℝ reflectX0Euc2_a5d (sphereLocalCoord4D w)).toLinearMap = -1 := by
    rw [reflectX0Euc2_a5d.hasFDerivAt.fderiv]
    let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B2, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, B2, reflectX0Euc2_a5d, EuclideanSpace.basisFun_apply]
  rw [hfun, transverseSign_comp_diffeo_right_a5d hf2_diff reflectX0Euc2_a5d.differentiableAt, hdet_ref, hcoord]
  norm_num; rfl

/-- Bijective framing `fderiv` preservation under `AnnularCInfFramedSphere.shiftFrame`. -/
lemma AnnularCInfFramedSphere.shiftFrame_bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    (hg_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ annularSphereLocalFramedMap4D g x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1)
    (x : SphereS2) (u : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g.shiftFrame v₀ r₀ hr₀ hball).framing (x, u)) ∘
        annularSphereLocalFramedMap4D (g.shiftFrame v₀ r₀ hr₀ hball) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, u.1))) := by
  let v_u : ClosedD2 := ⟨v₀ + r₀ • u.1, by
    rw [mem_closedBall_zero_iff]
    calc ‖v₀ + r₀ • u.1‖ ≤ ‖v₀‖ + ‖r₀ • u.1‖ := norm_add_le _ _
      _ = ‖v₀‖ + r₀ * ‖u.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      _ ≤ ‖v₀‖ + r₀ * 1 := by have := mem_closedBall_zero_iff.mp u.2; nlinarith
      _ ≤ 1 := by linarith⟩
  let A : Euc4 →L[ℝ] Euc4 :=
    ({ toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, r₀ • (euc4ToEuc2Prod z).2)
       map_add' := fun a b => by ext i; fin_cases i <;> (simp [euc2ProdToEuc4, euc4ToEuc2Prod]; try ring)
       map_smul' := fun c a => by ext i; fin_cases i <;> (simp [euc2ProdToEuc4, euc4ToEuc2Prod]; try ring) } :
      Euc4 →ₗ[ℝ] Euc4).toContinuousLinearMap
  let c0 : Euc4 := euc2ProdToEuc4 (0, v₀)
  let aff : Euc4 → Euc4 := fun z => A z + c0
  have hA_bij : Function.Bijective A := by
    let Ainv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, r₀⁻¹ • (euc4ToEuc2Prod z).2)
    refine ⟨Function.LeftInverse.injective (g := Ainv) fun z => ?_,
      Function.RightInverse.surjective (g := Ainv) fun z => ?_⟩
    · ext i; fin_cases i <;> simp [A, Ainv, euc2ProdToEuc4, euc4ToEuc2Prod, inv_mul_cancel_left₀ hr₀.ne']
    · ext i; fin_cases i <;> simp [A, Ainv, euc2ProdToEuc4, euc4ToEuc2Prod, mul_inv_cancel_left₀ hr₀.ne']
  have hfun : (chartAt Euc4 ((g.shiftFrame v₀ r₀ hr₀ hball).framing (x, u)) ∘
      annularSphereLocalFramedMap4D (g.shiftFrame v₀ r₀ hr₀ hball) x) =
      (chartAt Euc4 (g.framing (x, v_u)) ∘ annularSphereLocalFramedMap4D g x) ∘ aff := by
    funext z
    change chartAt Euc4 (g.framing (x, v_u)) (g.extMap (sphereLocalParam4D x (euc4ToEuc2Prod z).1,
        v₀ + r₀ • (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.framing (x, v_u)) (g.extMap (sphereLocalParam4D x (euc4ToEuc2Prod (aff z)).1,
        (euc4ToEuc2Prod (aff z)).2))
    congr 2
    exact Prod.ext
      (congrArg (sphereLocalParam4D x) (by ext i; fin_cases i <;> simp [aff, A, c0, euc2ProdToEuc4, euc4ToEuc2Prod]))
      (by ext i; fin_cases i <;> (simp [aff, A, c0, euc2ProdToEuc4, euc4ToEuc2Prod]; ring))
  have hpt : aff (euc2ProdToEuc4 (sphereLocalCoord4D x, u.1)) =
      euc2ProdToEuc4 (sphereLocalCoord4D x, v_u.1) := by
    ext i; fin_cases i <;> (simp [aff, A, c0, v_u, euc2ProdToEuc4, euc4ToEuc2Prod]; try ring)
  have hg_diff : DifferentiableAt ℝ (chartAt Euc4 (g.framing (x, v_u)) ∘ annularSphereLocalFramedMap4D g x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v_u.1)) := by
    have hval : annularSphereLocalFramedMap4D g x (euc2ProdToEuc4 (sphereLocalCoord4D x, v_u.1)) = g.framing (x, v_u) := by
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      change g.extMap (sphereLocalParam4D x (sphereLocalCoord4D x), v_u.1) = g.framing (x, v_u)
      rw [sphereLocalParam4D_apply_coord]; exact g.extMap_eq x v_u
    have hmd := (contMDiff_annularSphereLocalFramedMap4D g x).contMDiffAt (x := euc2ProdToEuc4 (sphereLocalCoord4D x, v_u.1))
    have hc_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (g.framing (x, v_u)))
        (annularSphereLocalFramedMap4D g x (euc2ProdToEuc4 (sphereLocalCoord4D x, v_u.1))) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := g.framing (x, v_u))).contMDiffAt
        ((chartAt Euc4 (g.framing (x, v_u))).open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (hc_md.comp _ hmd)).differentiableAt (by simp)
  have haff_fd : HasFDerivAt aff A (euc2ProdToEuc4 (sphereLocalCoord4D x, u.1)) :=
    (A.hasFDerivAt (x := _)).add_const c0
  have hcomp_fd := ((hpt.symm ▸ hg_diff.hasFDerivAt).comp _ haff_fd).fderiv
  rw [hfun, hcomp_fd, hpt]
  exact (hg_bij x v_u).comp hA_bij

/-- Orientation-preserving `SO(3)` rotation of `AnnularCInfFramedSphere M K` by `rotX90Euc3CLE`
(`(x₀, x₁, x₂) ↦ (x₀, x₂, -x₁)`): places `northPoleS2 = (0,0,1)` AND the entire `{x₁ = 0}`
meridian (including all arch crossings of `thinSuperEllipsoidSphere4D`!) onto the equator `z = 0`,
strictly inside the middle belt `{|z| < 3/8}` away from both tubing caps! -/
def AnnularCInfFramedSphere.rotX90
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) : AnnularCInfFramedSphere M K where
  framing :=
    { toFun := fun p => g.framing (rotX90SphereS2 p.1, p.2)
      continuous_toFun := g.framing.continuous.comp
        ((rotX90SphereS2.continuous.comp continuous_fst).prodMk continuous_snd) }
  disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨⟨w, v⟩, rfl⟩; exact ⟨(rotX90SphereS2 w, v), rfl⟩)
  locally_injective := fun p => by
    obtain ⟨U, hU, hU_inj⟩ := g.locally_injective (rotX90SphereS2 p.1, p.2)
    let φ : SphereS2 × ClosedD2 ≃ₜ SphereS2 × ClosedD2 := rotX90SphereS2.prodCongr (Homeomorph.refl ClosedD2)
    refine ⟨φ ⁻¹' U, φ.continuous.continuousAt.preimage_mem_nhds hU,
      fun a ha b hb hEq => φ.injective (hU_inj ha hb hEq)⟩
  extMap := fun p => g.extMap (rotX90Euc3CLE p.1, p.2)
  contMDiffOn_extMap := g.contMDiffOn_extMap.comp
    (rotX90Euc3CLE.contDiff.comp contDiff_fst |>.prodMk contDiff_snd).contMDiff.contMDiffOn
    (fun p hp => ⟨fun h0 => hp.1 (rotX90Euc3CLE.injective (h0.trans (map_zero _).symm)), trivial⟩)
  extMap_eq := fun x v => g.extMap_eq (rotX90SphereS2 x) v

lemma AnnularCInfFramedSphere.rotX90_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (w : SphereS2) :
    g.rotX90.core w = g.core (rotX90SphereS2 w) := rfl

lemma AnnularCInfFramedSphere.rotX90_range_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) :
    Set.range g.rotX90.framing = Set.range g.framing := by
  ext m; constructor
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨(rotX90SphereS2 w, v), rfl⟩
  · rintro ⟨⟨w, v⟩, rfl⟩; refine ⟨(rotX90SphereS2.symm w, v), ?_⟩
    change g.framing (rotX90SphereS2 (rotX90SphereS2.symm w), v) = g.framing (w, v)
    rw [rotX90SphereS2.apply_symm_apply]

/-- Helper: Bijectivity of `fderiv ℝ (chartAt ∘ annularSphereLocalFramedMap4D g y₀)` holds for ANY
hemisphere chart `y₀` hitting `x` at `u` (`sphereLocalParam4D y₀ u = x.1`) whenever `g` has
bijective framing `fderiv` at `(x, v)`. -/
lemma annularSphereLocalFramedMap4D_bijective_fderiv_of_hemisphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    {y₀ x : SphereS2} {u : Euc 2} {v : ClosedD2}
    (hy : sphereLocalParam4D y₀ u = x.1)
    (hg_bij : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ annularSphereLocalFramedMap4D g x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ annularSphereLocalFramedMap4D g y₀)
        (euc2ProdToEuc4 (u, v.1))) := by
  let e := chartAt Euc4 (g.framing (x, v))
  by_cases hsame : (0 ≤ y₀.1 2 ↔ 0 ≤ x.1 2)
  · have hmap : annularSphereLocalFramedMap4D g y₀ = annularSphereLocalFramedMap4D g x := by
      funext z; simp [annularSphereLocalFramedMap4D, annularLocalFramedMap4D, sphereLocalParam4D, hsame]
    have hu_eq : u = sphereLocalCoord4D x := by
      by_cases hy0 : 0 ≤ y₀.1 2
      · have hx0 : 0 ≤ x.1 2 := hsame.mp hy0
        have hhy : sphereS2HemispherePlus u = x.1 := by simpa [sphereLocalParam4D, hy0] using hy
        have hst : 0 < stereoDenom u := stereoDenom_pos u
        have h1x2 : 1 + x.1 2 = 2 / stereoDenom u := by
          rw [← hhy]; simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp [hst.ne']; ring
        refine PiLp.ext fun j => ?_; match j with
        | 0 =>
          simp only [sphereLocalCoord4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          rw [h1x2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hst.ne']
        | 1 =>
          simp only [sphereLocalCoord4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [h1x2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hst.ne']
      · have hx0 : ¬ (0 ≤ x.1 2) := fun h => hy0 (hsame.mpr h)
        have hhy : sphereS2HemisphereMinusOriented u = x.1 := by simpa [sphereLocalParam4D, hy0] using hy
        have hst : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := stereoDenom_pos _
        have h1x2 : 1 - x.1 2 = 2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
          rw [← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
            WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hst.ne']; ring
        refine PiLp.ext fun j => ?_; match j with
        | 0 =>
          simp only [sphereLocalCoord4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          rw [h1x2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
            WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hst.ne']
        | 1 =>
          simp only [sphereLocalCoord4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one]
          rw [h1x2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
            WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hst.ne']
    rw [hmap, hu_eq]; exact hg_bij
  · let pL : Euc4 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 2 = 4)
    let pR : Euc4 →L[ℝ] Euc 2 := projRight (rfl : 2 + 2 = 4)
    let eCLE : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
      ({ toFun := euc4ToEuc2Prod, invFun := euc2ProdToEuc4
         left_inv := euc2ProdToEuc4_euc4ToEuc2Prod, right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
         map_add' := fun a b => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
         map_smul' := fun c a => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
        Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv
    let T4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (invStereo2_a5d (pL z), pR z)
    have hpL_mk : ∀ a b : Euc 2, pL (euc2ProdToEuc4 (a, b)) = a := fun a b => by ext i; fin_cases i <;> rfl
    have hpR_mk : ∀ a b : Euc 2, pR (euc2ProdToEuc4 (a, b)) = b := fun a b => by ext i; fin_cases i <;> rfl
    have hu_ne : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      intro h0
      have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      by_cases hy0 : 0 ≤ y₀.1 2
      · have hx0 : ¬ (0 ≤ x.1 2) := fun h => hsame ⟨fun _ => h, fun _ => hy0⟩
        have hhy : sphereS2HemispherePlus u = x.1 := by simpa [sphereLocalParam4D, hy0] using hy
        have hx2 : x.1 2 = 1 := by rw [← hhy]; simp [sphereS2HemispherePlus, stereoDenom, hu0, hu1]
        linarith
      · have hx0 : 0 ≤ x.1 2 := by by_contra h; exact hsame ⟨fun h' => False.elim (hy0 h'), fun h' => False.elim (h h')⟩
        have hhy : sphereS2HemisphereMinusOriented u = x.1 := by simpa [sphereLocalParam4D, hy0] using hy
        have hx2 : x.1 2 = -1 := by
          rw [← hhy]; simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom, hu0, hu1]
        linarith
    obtain ⟨hinv_d, hinv_det, _, _, _⟩ := invStereo2_a5d_props u hu_ne
    have hinv_eq : invStereo2_a5d u = sphereLocalCoord4D x := by
      by_cases hy0 : 0 ≤ y₀.1 2
      · have hx0 : ¬ (0 ≤ x.1 2) := fun h => hsame ⟨fun _ => h, fun _ => hy0⟩
        have hhy : sphereS2HemispherePlus u = x.1 := by simpa [sphereLocalParam4D, hy0] using hy
        have hst : 0 < stereoDenom u := stereoDenom_pos u
        have h1x2 : 1 - x.1 2 = 2 * (u 0 ^ 2 + u 1 ^ 2) / stereoDenom u := by
          rw [← hhy]; simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp [hst.ne']; ring
        refine PiLp.ext fun j => ?_; match j with
        | 0 =>
          simp only [invStereo2_a5d, sphereLocalCoord4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          rw [h1x2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          field_simp [hu_ne, hst.ne']
        | 1 =>
          simp only [invStereo2_a5d, sphereLocalCoord4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [h1x2, ← hhy]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [hu_ne, hst.ne']
      · have hx0 : 0 ≤ x.1 2 := by by_contra h; exact hsame ⟨fun h' => False.elim (hy0 h'), fun h' => False.elim (h h')⟩
        have hhy : sphereS2HemisphereMinusOriented u = x.1 := by simpa [sphereLocalParam4D, hy0] using hy
        have hst : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := stereoDenom_pos _
        have h1x2 : 1 + x.1 2 = 2 * (u 0 ^ 2 + u 1 ^ 2) / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
          rw [← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
            WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hst.ne']; ring
        refine PiLp.ext fun j => ?_; match j with
        | 0 =>
          simp only [invStereo2_a5d, sphereLocalCoord4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
          rw [h1x2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
            WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hu_ne, hst.ne']
        | 1 =>
          simp only [invStereo2_a5d, sphereLocalCoord4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one]
          rw [h1x2, ← hhy]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
            WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hu_ne, hst.ne']
    let z0 := euc2ProdToEuc4 (u, v.1)
    have hT4_z0 : T4 z0 = euc2ProdToEuc4 (sphereLocalCoord4D x, v.1) := by
      dsimp only [T4, z0]; rw [hpL_mk, hpR_mk, hinv_eq]
    have hopen_nz : IsOpen {z : Euc4 | pL z 0 ^ 2 + pL z 1 ^ 2 ≠ 0} :=
      isOpen_ne.preimage ((((PiLp.continuous_apply 2 _ 0).comp pL.continuous).pow 2).add
        (((PiLp.continuous_apply 2 _ 1).comp pL.continuous).pow 2))
    have hz0_nz : pL z0 0 ^ 2 + pL z0 1 ^ 2 ≠ 0 := by rw [show pL z0 = u from hpL_mk u v.1]; exact hu_ne
    have hev : (e ∘ annularSphereLocalFramedMap4D g y₀) =ᶠ[𝓝 z0]
        (e ∘ annularSphereLocalFramedMap4D g x) ∘ T4 := by
      filter_upwards [hopen_nz.mem_nhds hz0_nz] with z hz
      have hp := invStereo2_a5d_props (pL z) hz
      change e (g.extMap (sphereLocalParam4D y₀ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) =
        e (g.extMap (sphereLocalParam4D x (euc4ToEuc2Prod (T4 z)).1, (euc4ToEuc2Prod (T4 z)).2))
      have hL1 : (euc4ToEuc2Prod z).1 = pL z := by ext i; fin_cases i <;> rfl
      have hR1 : (euc4ToEuc2Prod z).2 = pR z := by ext i; fin_cases i <;> rfl
      have hL2 : (euc4ToEuc2Prod (T4 z)).1 = invStereo2_a5d (pL z) := by
        dsimp only [T4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hR2 : (euc4ToEuc2Prod (T4 z)).2 = pR z := by
        dsimp only [T4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hL1, hR1, hL2, hR2]
      by_cases hy0 : 0 ≤ y₀.1 2
      · have hx0 : ¬ (0 ≤ x.1 2) := fun h => hsame ⟨fun _ => h, fun _ => hy0⟩
        simp only [sphereLocalParam4D, hy0, hx0, ↓reduceIte, hp.2.2.2.1]
      · have hx0 : 0 ≤ x.1 2 := by by_contra h; exact hsame ⟨fun h' => False.elim (hy0 h'), fun h' => False.elim (h h')⟩
        simp only [sphereLocalParam4D, hy0, hx0, ↓reduceIte, hp.2.2.2.2]
    have hT4_fd : HasFDerivAt T4
        (eCLE.symm.toContinuousLinearMap.comp (((fderiv ℝ invStereo2_a5d u).comp pL).prod pR)) z0 := by
      have h1 : HasFDerivAt (fun z : Euc4 => invStereo2_a5d (pL z)) ((fderiv ℝ invStereo2_a5d u).comp pL) z0 := by
        have hraw := ((hpL_mk u v.1).symm ▸ hinv_d.hasFDerivAt).comp z0 pL.hasFDerivAt
        rwa [hpL_mk u v.1] at hraw
      exact eCLE.symm.hasFDerivAt.comp z0 (h1.prodMk pR.hasFDerivAt)
    have hT4_bij : Function.Bijective (fderiv ℝ T4 z0) := by
      rw [hT4_fd.fderiv]
      have hinv_inj : Function.Injective (fderiv ℝ invStereo2_a5d u) := by
        have hunit : IsUnit (fderiv ℝ invStereo2_a5d u).toLinearMap :=
          (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hinv_det.ne')
        exact ((Module.End.isUnit_iff _).mp hunit).1
      have hinj : Function.Injective
          (eCLE.symm.toContinuousLinearMap.comp (((fderiv ℝ invStereo2_a5d u).comp pL).prod pR)) := by
        intro a b hEq
        have hp := congrArg eCLE hEq
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp
        have hL : pL a = pL b := hinv_inj hp.1
        have hR : pR a = pR b := hp.2
        ext i; fin_cases i
        · exact congrArg (fun w : Euc 2 => w 0) hL
        · exact congrArg (fun w : Euc 2 => w 1) hL
        · exact congrArg (fun w : Euc 2 => w 0) hR
        · exact congrArg (fun w : Euc 2 => w 1) hR
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hg_diff : DifferentiableAt ℝ (e ∘ annularSphereLocalFramedMap4D g x) (T4 z0) := by
      rw [hT4_z0]
      have hval : annularSphereLocalFramedMap4D g x (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) = g.framing (x, v) := by
        dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change g.extMap (sphereLocalParam4D x (sphereLocalCoord4D x), v.1) = g.framing (x, v)
        rw [sphereLocalParam4D_apply_coord]; exact g.extMap_eq x v
      have hmd := (contMDiff_annularSphereLocalFramedMap4D g x).contMDiffAt
        (x := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))
      have he_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e
          (annularSphereLocalFramedMap4D g x (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) :=
        (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := g.framing (x, v))).contMDiffAt
          (e.open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (he_md.comp _ hmd)).differentiableAt (by simp)
    rw [hev.fderiv_eq, (hg_diff.hasFDerivAt.comp z0 hT4_fd.differentiableAt.hasFDerivAt).fderiv, hT4_z0]
    exact hg_bij.comp hT4_bij

/-- Bijective framing `fderiv` preservation under `AnnularCInfFramedSphere.reverseOrientZ`. -/
lemma AnnularCInfFramedSphere.reverseOrientZ_bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    (hg_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ annularSphereLocalFramedMap4D g x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.reverseOrientZ.framing (x, v)) ∘
        annularSphereLocalFramedMap4D g.reverseOrientZ x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let y_opp : SphereS2 := if 0 ≤ x.1 2 then southPoleS2 else northPoleS2
  have hrel : ∀ u : Euc 2,
      reflectZEuc3CLE (sphereLocalParam4D x u) = sphereLocalParam4D y_opp (reflectX1Euc2_a5d u) := fun u => by
    by_cases hx : 0 ≤ x.1 2
    · have hy : ¬ (0 ≤ y_opp.1 2) := by simp [y_opp, hx, southPoleS2]
      ext i; fin_cases i <;>
        (simp [sphereLocalParam4D, hx, hy, reflectZEuc3CLE, reflectX1Euc2_a5d,
          sphereS2HemispherePlus, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; try ring)
    · have hy : 0 ≤ y_opp.1 2 := by simp [y_opp, hx, northPoleS2]
      ext i; fin_cases i <;>
        (simp [sphereLocalParam4D, hx, hy, reflectZEuc3CLE, reflectX1Euc2_a5d,
          sphereS2HemispherePlus, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; try ring)
  have hy_hit : sphereLocalParam4D y_opp (reflectX1Euc2_a5d (sphereLocalCoord4D x)) = (reflectZSphereS2 x).1 := by
    rw [← hrel, sphereLocalParam4D_apply_coord]; rfl
  let R4 : Euc4 ≃L[ℝ] Euc4 :=
    ({ toFun := fun z => WithLp.toLp 2 ![z 0, -z 1, z 2, z 3]
       invFun := fun z => WithLp.toLp 2 ![z 0, -z 1, z 2, z 3]
       left_inv := fun z => by ext i; fin_cases i <;> simp
       right_inv := fun z => by ext i; fin_cases i <;> simp
       map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
      Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv
  have hfun : (chartAt Euc4 (g.reverseOrientZ.framing (x, v)) ∘
      annularSphereLocalFramedMap4D g.reverseOrientZ x) =
      (chartAt Euc4 (g.framing (reflectZSphereS2 x, v)) ∘ annularSphereLocalFramedMap4D g y_opp) ∘ R4 := by
    funext z
    change chartAt Euc4 (g.framing (reflectZSphereS2 x, v))
        (g.extMap (reflectZEuc3CLE (sphereLocalParam4D x (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.framing (reflectZSphereS2 x, v))
        (g.extMap (sphereLocalParam4D y_opp (euc4ToEuc2Prod (R4 z)).1, (euc4ToEuc2Prod (R4 z)).2))
    rw [hrel]
    congr 1
  have hpt : R4 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) =
      euc2ProdToEuc4 (reflectX1Euc2_a5d (sphereLocalCoord4D x), v.1) := by
    ext i; fin_cases i <;> simp [R4, reflectX1Euc2_a5d, euc2ProdToEuc4]
  have hg_diff : DifferentiableAt ℝ
      (chartAt Euc4 (g.framing (reflectZSphereS2 x, v)) ∘ annularSphereLocalFramedMap4D g y_opp)
      (euc2ProdToEuc4 (reflectX1Euc2_a5d (sphereLocalCoord4D x), v.1)) := by
    have hval : annularSphereLocalFramedMap4D g y_opp
        (euc2ProdToEuc4 (reflectX1Euc2_a5d (sphereLocalCoord4D x), v.1)) = g.framing (reflectZSphereS2 x, v) := by
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      change g.extMap (sphereLocalParam4D y_opp (reflectX1Euc2_a5d (sphereLocalCoord4D x)), v.1) = _
      rw [hy_hit]; exact g.extMap_eq (reflectZSphereS2 x) v
    have hmd := (contMDiff_annularSphereLocalFramedMap4D g y_opp).contMDiffAt
      (x := euc2ProdToEuc4 (reflectX1Euc2_a5d (sphereLocalCoord4D x), v.1))
    have hc_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (g.framing (reflectZSphereS2 x, v)))
        (annularSphereLocalFramedMap4D g y_opp (euc2ProdToEuc4 (reflectX1Euc2_a5d (sphereLocalCoord4D x), v.1))) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := g.framing (reflectZSphereS2 x, v))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (hc_md.comp _ hmd)).differentiableAt (by simp)
  have hcomp_fd := ((hpt.symm ▸ hg_diff.hasFDerivAt).comp _ R4.hasFDerivAt).fderiv
  rw [hfun, hcomp_fd, hpt]
  exact (annularSphereLocalFramedMap4D_bijective_fderiv_of_hemisphere g hy_hit
    (hg_bij (reflectZSphereS2 x) v)).comp R4.bijective

/-- Bijective framing `fderiv` preservation under `AnnularCInfFramedSphere.reverseOrient`. -/
lemma AnnularCInfFramedSphere.reverseOrient_bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    (hg_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ annularSphereLocalFramedMap4D g x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.reverseOrient.framing (x, v)) ∘
        annularSphereLocalFramedMap4D g.reverseOrient x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  have hrel : ∀ u : Euc 2,
      reflectX0Euc3CLE (sphereLocalParam4D x u) = sphereLocalParam4D (reflectX0SphereS2 x) (reflectX0Euc2_a5d u) := fun u => by
    have h2 : (reflectX0SphereS2 x).1 2 = x.1 2 := rfl
    by_cases hx : 0 ≤ x.1 2
    · ext i; fin_cases i <;>
        (simp [sphereLocalParam4D, hx, h2, reflectX0Euc3CLE, reflectX0Euc2_a5d,
          sphereS2HemispherePlus, stereoDenom]; try ring)
    · ext i; fin_cases i <;>
        (simp [sphereLocalParam4D, hx, h2, reflectX0Euc3CLE, reflectX0Euc2_a5d,
          sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; try ring)
  have hcoord : reflectX0Euc2_a5d (sphereLocalCoord4D x) = sphereLocalCoord4D (reflectX0SphereS2 x) := by
    by_cases hx : 0 ≤ x.1 2 <;> (ext i; fin_cases i <;>
      (simp [sphereLocalCoord4D, hx, reflectX0Euc2_a5d, reflectX0SphereS2, reflectX0Euc3CLE]; try ring))
  let R4 : Euc4 ≃L[ℝ] Euc4 :=
    ({ toFun := fun z => WithLp.toLp 2 ![-z 0, z 1, z 2, z 3]
       invFun := fun z => WithLp.toLp 2 ![-z 0, z 1, z 2, z 3]
       left_inv := fun z => by ext i; fin_cases i <;> simp
       right_inv := fun z => by ext i; fin_cases i <;> simp
       map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
      Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv
  have hfun : (chartAt Euc4 (g.reverseOrient.framing (x, v)) ∘
      annularSphereLocalFramedMap4D g.reverseOrient x) =
      (chartAt Euc4 (g.framing (reflectX0SphereS2 x, v)) ∘
        annularSphereLocalFramedMap4D g (reflectX0SphereS2 x)) ∘ R4 := by
    funext z
    change chartAt Euc4 (g.framing (reflectX0SphereS2 x, v))
        (g.extMap (reflectX0Euc3CLE (sphereLocalParam4D x (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.framing (reflectX0SphereS2 x, v))
        (g.extMap (sphereLocalParam4D (reflectX0SphereS2 x) (euc4ToEuc2Prod (R4 z)).1, (euc4ToEuc2Prod (R4 z)).2))
    rw [hrel]
    congr 1
  have hpt : R4 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) =
      euc2ProdToEuc4 (sphereLocalCoord4D (reflectX0SphereS2 x), v.1) := by
    rw [← hcoord]; ext i; fin_cases i <;> simp [R4, reflectX0Euc2_a5d, euc2ProdToEuc4]
  have hg_diff : DifferentiableAt ℝ
      (chartAt Euc4 (g.framing (reflectX0SphereS2 x, v)) ∘
        annularSphereLocalFramedMap4D g (reflectX0SphereS2 x))
      (euc2ProdToEuc4 (sphereLocalCoord4D (reflectX0SphereS2 x), v.1)) := by
    have hval : annularSphereLocalFramedMap4D g (reflectX0SphereS2 x)
        (euc2ProdToEuc4 (sphereLocalCoord4D (reflectX0SphereS2 x), v.1)) = g.framing (reflectX0SphereS2 x, v) := by
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      change g.extMap (sphereLocalParam4D (reflectX0SphereS2 x) (sphereLocalCoord4D (reflectX0SphereS2 x)), v.1) = _
      rw [sphereLocalParam4D_apply_coord]; exact g.extMap_eq (reflectX0SphereS2 x) v
    have hmd := (contMDiff_annularSphereLocalFramedMap4D g (reflectX0SphereS2 x)).contMDiffAt
      (x := euc2ProdToEuc4 (sphereLocalCoord4D (reflectX0SphereS2 x), v.1))
    have hc_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (g.framing (reflectX0SphereS2 x, v)))
        (annularSphereLocalFramedMap4D g (reflectX0SphereS2 x)
          (euc2ProdToEuc4 (sphereLocalCoord4D (reflectX0SphereS2 x), v.1))) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := g.framing (reflectX0SphereS2 x, v))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (hc_md.comp _ hmd)).differentiableAt (by simp)
  have hcomp_fd := ((hpt.symm ▸ hg_diff.hasFDerivAt).comp _ R4.hasFDerivAt).fderiv
  rw [hfun, hcomp_fd, hpt]
  exact (hg_bij (reflectX0SphereS2 x) v).comp R4.bijective

/-- Holomorphic Möbius map `mobiusRotX_a5d s` (`s = ±1`) representing `rotX90Euc3CLE` in stereographic
coordinates: `u ↦ (2u₀ / r, -s(1 - u₀² - u₁²) / r)` where `r = u₀² + (u₁ + s)²`. -/
private def mobiusRotX_a5d (s : ℝ) (u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![2 * u 0 / (u 0 ^ 2 + (u 1 + s) ^ 2),
    -s * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + s) ^ 2)]

private lemma mobiusRotX_a5d_props {s : ℝ} (hs : s ^ 2 = 1) (u : Euc 2)
    (hu : u 0 ^ 2 + (u 1 + s) ^ 2 ≠ 0) :
    DifferentiableAt ℝ (mobiusRotX_a5d s) u ∧
    0 < LinearMap.det (fderiv ℝ (mobiusRotX_a5d s) u).toLinearMap := by
  have hp0 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0) u := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 1) u := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0 ^ 2 + (x 1 + s) ^ 2) u :=
    (hp0.pow 2).add ((hp1.add contDiffAt_const).pow 2)
  have h0 : ContDiffAt ℝ ∞ (fun x : Euc 2 => 2 * x 0 / (x 0 ^ 2 + (x 1 + s) ^ 2)) u :=
    (contDiffAt_const.mul hp0).div hr hu
  have h1 : ContDiffAt ℝ ∞ (fun x : Euc 2 => -s * (1 - x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + (x 1 + s) ^ 2)) u :=
    (contDiffAt_const.mul ((contDiffAt_const.sub (hp0.pow 2)).sub (hp1.pow 2))).div hr hu
  have hcd : ContDiffAt ℝ ∞ (mobiusRotX_a5d s) u :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp u
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact h0; exact h1)
  refine ⟨hcd.differentiableAt (by simp), ?_⟩
  set r := u 0 ^ 2 + (u 1 + s) ^ 2
  set a := 2 * ((u 1 + s) ^ 2 - u 0 ^ 2) / r ^ 2
  set b := 4 * u 0 * (u 1 + s) / r ^ 2
  have hdr : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2 + (x 1 + s) ^ 2)
      ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
       (2 * (u 1 + s)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) u := by
    have hsq0 : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2)
        ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)).pow 2).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro w; simp)
    have hsq1 : HasFDerivAt (fun x : Euc 2 => (x 1 + s) ^ 2)
        ((2 * (u 1 + s)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)).add_const s).pow 2).congr_fderiv
        (by
          apply ContinuousLinearMap.ext; intro w
          simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]; rfl)
    exact hsq0.add hsq1
  have hinv_r : HasFDerivAt (fun x : Euc 2 => (x 0 ^ 2 + (x 1 + s) ^ 2)⁻¹)
      ((-(1 / r ^ 2)) • ((2 * u 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (2 * (u 1 + s)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) u :=
    ((hasFDerivAt_inv hu).comp u hdr).congr_fderiv (by
      apply ContinuousLinearMap.ext; intro w; simp [r]; ring)
  have hnum0 : HasFDerivAt (fun x : Euc 2 => 2 * x 0)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)).const_mul 2
  have hd0 : HasFDerivAt (fun x : Euc 2 => 2 * x 0 / (x 0 ^ 2 + (x 1 + s) ^ 2))
      (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + (-b) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    have hmul := hnum0.mul hinv_r
    have heq : ((fun x : Euc 2 => 2 * x 0) * (fun x : Euc 2 => (x 0 ^ 2 + (x 1 + s) ^ 2)⁻¹)) =
        fun x : Euc 2 => 2 * x 0 / (x 0 ^ 2 + (x 1 + s) ^ 2) := by
      funext x; exact (div_eq_mul_inv _ _).symm
    rw [heq] at hmul
    exact hmul.congr_fderiv (by
      apply ContinuousLinearMap.ext; intro w
      simp [a, b, r]; field_simp [hu]; ring)
  have hnum1 : HasFDerivAt (fun x : Euc 2 => -s * (1 - x 0 ^ 2 - x 1 ^ 2))
      ((2 * s * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (2 * s * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    have hsq0 : HasFDerivAt (fun x : Euc 2 => x 0 ^ 2)
        ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)).pow 2).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro w; simp)
    have hsq1 : HasFDerivAt (fun x : Euc 2 => x 1 ^ 2)
        ((2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)).pow 2).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro w; simp)
    exact ((((hasFDerivAt_const (1 : ℝ) u).sub hsq0).sub hsq1).const_mul (-s)).congr_fderiv (by
      apply ContinuousLinearMap.ext; intro w; simp; ring)
  have hd1 : HasFDerivAt (fun x : Euc 2 => -s * (1 - x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + (x 1 + s) ^ 2))
      (b • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + a • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    have hmul := hnum1.mul hinv_r
    have heq : ((fun x : Euc 2 => -s * (1 - x 0 ^ 2 - x 1 ^ 2)) * (fun x : Euc 2 => (x 0 ^ 2 + (x 1 + s) ^ 2)⁻¹)) =
        fun x : Euc 2 => -s * (1 - x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + (x 1 + s) ^ 2) := by
      funext x; exact (div_eq_mul_inv _ _).symm
    rw [heq] at hmul
    exact hmul.congr_fderiv (by
      apply ContinuousLinearMap.ext; intro w
      change (-s * (1 - u 0 ^ 2 - u 1 ^ 2)) * (-(1 / r ^ 2) * ((2 * u 0) * w 0 + (2 * (u 1 + s)) * w 1)) +
          r⁻¹ * ((2 * s * u 0) * w 0 + (2 * s * u 1) * w 1) =
        b * w 0 + a * w 1
      dsimp only [a, b]; field_simp [hu]; dsimp only [r]
      linear_combination ((4 * u 0 * u 1 + 2 * s * u 0) * w 0 + (2 * u 1 ^ 2 + 2 * s * u 1 - 2 * u 0 ^ 2) * w 1) * hs)
  let L_mob : Euc 2 →L[ℝ] Euc 2 :=
    ({ toFun := fun w => WithLp.toLp 2 ![a * w 0 + (-b) * w 1, b * w 0 + a * w 1]
       map_add' := fun x y => by ext i; fin_cases i <;> (simp; ring)
       map_smul' := fun c x => by ext i; fin_cases i <;> (simp; ring) } : Euc 2 →ₗ[ℝ] Euc 2).toContinuousLinearMap
  have hL : HasFDerivAt (mobiusRotX_a5d s) L_mob u := by
    let df_pi : Euc 2 →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi
      ![a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + (-b) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2),
        b • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + a • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)]
    have hpi : HasFDerivAt
        (fun x : Euc 2 => ![2 * x 0 / (x 0 ^ 2 + (x 1 + s) ^ 2), -s * (1 - x 0 ^ 2 - x 1 ^ 2) / (x 0 ^ 2 + (x 1 + s) ^ 2)])
        df_pi u := hasFDerivAt_pi.mpr (fun i => by fin_cases i; exact hd0; exact hd1)
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp u hpi).congr_fderiv (by
      apply ContinuousLinearMap.ext; intro w; ext i; fin_cases i <;> simp [L_mob, df_pi])
  rw [hL.fderiv]
  let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix B2, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix B2 B2 L_mob.toLinearMap 0 0 = a := by
    simp [LinearMap.toMatrix_apply, B2, L_mob, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix B2 B2 L_mob.toLinearMap 0 1 = -b := by
    simp [LinearMap.toMatrix_apply, B2, L_mob, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix B2 B2 L_mob.toLinearMap 1 0 = b := by
    simp [LinearMap.toMatrix_apply, B2, L_mob, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix B2 B2 L_mob.toLinearMap 1 1 = a := by
    simp [LinearMap.toMatrix_apply, B2, L_mob, EuclideanSpace.basisFun_apply]
  rw [h00, h01, h10, h11]
  have hval : a * a - (-b) * b = 4 / r ^ 2 := by
    dsimp only [a, b]; field_simp [hu]; dsimp only [r]; ring
  rw [hval]; positivity

private lemma rotX90_sphereParam_identities (u : Euc 2) :
    (u 0 ^ 2 + (u 1 - 1) ^ 2 ≠ 0 →
      rotX90Euc3CLE (sphereS2HemispherePlus u) = sphereS2HemispherePlus (mobiusRotX_a5d (-1) u)) ∧
    (u 0 ^ 2 + (u 1 + 1) ^ 2 ≠ 0 →
      rotX90Euc3CLE (sphereS2HemispherePlus u) = sphereS2HemisphereMinusOriented (mobiusRotX_a5d 1 u)) ∧
    (u 0 ^ 2 + (u 1 + 1) ^ 2 ≠ 0 →
      rotX90Euc3CLE (sphereS2HemisphereMinusOriented u) = sphereS2HemispherePlus (mobiusRotX_a5d 1 u)) := by
  have hst : 0 < stereoDenom u := stereoDenom_pos u
  have hst_m : (1 : ℝ) + u 0 ^ 2 + (-u 1) ^ 2 ≠ 0 := by positivity
  refine ⟨fun hm => ?_, fun hp => ?_, fun hp => ?_⟩
  · have hm' : u 0 ^ 2 + (u 1 + -1) ^ 2 ≠ 0 := by simpa [sub_eq_add_neg] using hm
    have hden : 1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + -1) ^ 2)) ^ 2 +
        (-(-1) * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + -1) ^ 2)) ^ 2 =
        2 * (1 + u 0 ^ 2 + u 1 ^ 2) / (u 0 ^ 2 + (u 1 + -1) ^ 2) := by
      field_simp [hm']; ring
    ext i; fin_cases i
    · change 2 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2) =
        2 * (2 * u 0 / (u 0 ^ 2 + (u 1 + -1) ^ 2)) /
          (1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + -1) ^ 2)) ^ 2 +
            (-(-1) * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + -1) ^ 2)) ^ 2)
      rw [hden]; field_simp [hm', hst.ne']
    · change (1 - u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2) =
        2 * (-(-1) * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + -1) ^ 2)) /
          (1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + -1) ^ 2)) ^ 2 +
            (-(-1) * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + -1) ^ 2)) ^ 2)
      rw [hden]; field_simp [hm', hst.ne']
    · change -(2 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2)) =
        (1 - (2 * u 0 / (u 0 ^ 2 + (u 1 + -1) ^ 2)) ^ 2 -
          (-(-1) * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + -1) ^ 2)) ^ 2) /
          (1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + -1) ^ 2)) ^ 2 +
            (-(-1) * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + -1) ^ 2)) ^ 2)
      rw [hden]; field_simp [hm', hst.ne']; ring
  · have hden : 1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 +
        (-(-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2))) ^ 2 =
        2 * (1 + u 0 ^ 2 + u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2) := by
      field_simp [hp]; ring
    ext i; fin_cases i
    · change 2 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2) =
        2 * (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) /
          (1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 +
            (-(-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2))) ^ 2)
      rw [hden]; field_simp [hp, hst.ne']
    · change (1 - u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2) =
        2 * (-(-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2))) /
          (1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 +
            (-(-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2))) ^ 2)
      rw [hden]; field_simp [hp, hst.ne']
    · change -(2 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2)) =
        ((2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 +
          (-(-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2))) ^ 2 - 1) /
          (1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 +
            (-(-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2))) ^ 2)
      rw [hden]; field_simp [hp, hst.ne']; ring
  · have hden : 1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 +
        (-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 =
        2 * (1 + u 0 ^ 2 + u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2) := by
      field_simp [hp]; ring
    ext i; fin_cases i
    · change 2 * u 0 / (1 + u 0 ^ 2 + (-u 1) ^ 2) =
        2 * (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) /
          (1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 +
            (-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2)
      rw [hden]; field_simp [hp, hst_m]
    · change (u 0 ^ 2 + (-u 1) ^ 2 - 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2) =
        2 * (-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2)) /
          (1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 +
            (-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2)
      rw [hden]; field_simp [hp, hst_m]; ring
    · change -(2 * (-u 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2)) =
        (1 - (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 -
          (-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2) /
          (1 + (2 * u 0 / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2 +
            (-1 * (1 - u 0 ^ 2 - u 1 ^ 2) / (u 0 ^ 2 + (u 1 + 1) ^ 2)) ^ 2)
      rw [hden]; field_simp [hp, hst_m]; ring

/-- **Orientation Preservation for `AnnularCInfFramedSphere.rotX90`**:
`manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g.rotX90 w) a (sphereLocalCoord4D w)`
equals `manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g (rotX90SphereS2 w)) a (sphereLocalCoord4D (rotX90SphereS2 w))`! -/
theorem manifoldTransverseSign4D_annular_rotX90_right
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (g : AnnularCInfFramedSphere M K)
    {α : Euc 2 → M} {a : Euc 2} (w : SphereS2) (hpt : α a = g.rotX90.core w) :
    manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g.rotX90 w) a (sphereLocalCoord4D w) =
      manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D g (rotX90SphereS2 w))
        a (sphereLocalCoord4D (rotX90SphereS2 w)) := by
  let u := sphereLocalCoord4D w
  have hcase : ∃ (y₀ : SphereS2) (s : ℝ), s ^ 2 = 1 ∧
      u 0 ^ 2 + (u 1 + s) ^ 2 ≠ 0 ∧
      (∀ᶠ v in 𝓝 u, rotX90Euc3CLE (sphereLocalParam4D w v) = sphereLocalParam4D y₀ (mobiusRotX_a5d s v)) := by
    by_cases hw : 0 ≤ w.1 2
    · by_cases hm : u 0 ^ 2 + (u 1 - 1) ^ 2 ≠ 0
      · have hopen : IsOpen {v : Euc 2 | v 0 ^ 2 + (v 1 - 1) ^ 2 ≠ 0} :=
          isOpen_ne.preimage (((PiLp.continuous_apply 2 _ 0).pow 2).add
            (((PiLp.continuous_apply 2 _ 1).sub continuous_const).pow 2))
        refine ⟨northPoleS2, -1, by norm_num, by simpa [sub_eq_add_neg] using hm, ?_⟩
        filter_upwards [hopen.mem_nhds hm] with v hv
        have hnp : (0 : ℝ) ≤ northPoleS2.1 2 := by simp [northPoleS2]
        simp only [sphereLocalParam4D, hw, hnp, ↓reduceIte]
        exact (rotX90_sphereParam_identities v).1 hv
      · push Not at hm
        have hu1 : u 1 = 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 1)]
        have hp : u 0 ^ 2 + (u 1 + 1) ^ 2 ≠ 0 := by rw [hu1]; positivity
        have hopen : IsOpen {v : Euc 2 | v 0 ^ 2 + (v 1 + 1) ^ 2 ≠ 0} :=
          isOpen_ne.preimage (((PiLp.continuous_apply 2 _ 0).pow 2).add
            (((PiLp.continuous_apply 2 _ 1).add continuous_const).pow 2))
        refine ⟨southPoleS2, 1, by norm_num, hp, ?_⟩
        filter_upwards [hopen.mem_nhds hp] with v hv
        have hsp : ¬ ((0 : ℝ) ≤ southPoleS2.1 2) := by simp [southPoleS2]
        simp only [sphereLocalParam4D, hw, hsp, ↓reduceIte]
        exact (rotX90_sphereParam_identities v).2.1 hv
    · have hlt : w.1 2 < 0 := not_le.mp hw
      have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      have hu1_gt : -1 < u 1 := by
        have hu1_def : u 1 = -(w.1 1 / (1 - w.1 2)) := by simp [u, sphereLocalCoord4D, hw]
        rw [hu1_def]
        have hden : 0 < 1 - w.1 2 := by linarith
        have hlt1 : w.1 1 < 1 - w.1 2 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1 + w.1 2)]
        have hdiv : w.1 1 / (1 - w.1 2) < 1 := (div_lt_one hden).mpr hlt1
        linarith
      have hp : u 0 ^ 2 + (u 1 + 1) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (u 0)]
      have hopen : IsOpen {v : Euc 2 | v 0 ^ 2 + (v 1 + 1) ^ 2 ≠ 0} :=
        isOpen_ne.preimage (((PiLp.continuous_apply 2 _ 0).pow 2).add
          (((PiLp.continuous_apply 2 _ 1).add continuous_const).pow 2))
      refine ⟨northPoleS2, 1, by norm_num, hp, ?_⟩
      filter_upwards [hopen.mem_nhds hp] with v hv
      have hnp : (0 : ℝ) ≤ northPoleS2.1 2 := by simp [northPoleS2]
      simp only [sphereLocalParam4D, hw, hnp, ↓reduceIte]
      exact (rotX90_sphereParam_identities v).2.2 hv
  rcases hcase with ⟨y₀, s, hs, hu_nz, hev_p⟩
  have hy_hit : sphereLocalParam4D y₀ (mobiusRotX_a5d s u) = (rotX90SphereS2 w).1 := by
    rw [← hev_p.self_of_nhds, sphereLocalParam4D_apply_coord]; rfl
  rw [← manifoldTransverseSign4D_annular_invariant_right orient g hy_hit]
  dsimp only [manifoldTransverseSign4D]
  congr 1
  let e := chartAt Euc4 (α a)
  have hev : (e ∘ annularSphereLocalCoreMap4D g.rotX90 w) =ᶠ[𝓝 u]
      (e ∘ annularSphereLocalCoreMap4D g y₀) ∘ mobiusRotX_a5d s :=
    hev_p.mono fun v hv => by
      change e (g.extMap (rotX90Euc3CLE (sphereLocalParam4D w v), 0)) =
        e (g.extMap (sphereLocalParam4D y₀ (mobiusRotX_a5d s v), 0))
      rw [hv]
  have hts_eq : transverseSign (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ annularSphereLocalCoreMap4D g.rotX90 w) a u =
      transverseSign (rfl : 2 + 2 = 4) (e ∘ α) ((e ∘ annularSphereLocalCoreMap4D g y₀) ∘ mobiusRotX_a5d s) a u := by
    unfold transverseSign transverseDiffMap; rw [hev.fderiv_eq]
  rw [hts_eq]
  obtain ⟨hm_d, hm_det⟩ := mobiusRotX_a5d_props hs u hu_nz
  have hf2_diff : DifferentiableAt ℝ (e ∘ annularSphereLocalCoreMap4D g y₀) (mobiusRotX_a5d s u) := by
    have hval : annularSphereLocalCoreMap4D g y₀ (mobiusRotX_a5d s u) = α a := by
      rw [hpt]; change g.extMap (sphereLocalParam4D y₀ (mobiusRotX_a5d s u), 0) = g.core (rotX90SphereS2 w)
      rw [hy_hit]; exact g.extMap_eq (rotX90SphereS2 w) ⟨0, mem_closedBall_self zero_le_one⟩
    have hmd := (contMDiff_annularSphereLocalCoreMap4D g y₀).contMDiffAt (x := mobiusRotX_a5d s u)
    have he_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e
        (annularSphereLocalCoreMap4D g y₀ (mobiusRotX_a5d s u)) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := α a)).contMDiffAt
        (e.open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 (α a)))
    exact (contMDiffAt_iff_contDiffAt.mp (he_md.comp _ hmd)).differentiableAt (by simp)
  rw [transverseSign_comp_diffeo_right_a5d hf2_diff hm_d]
  simp only [hm_det, ↓reduceIte, one_mul]; rfl

/-- Bijective framing `fderiv` preservation under `AnnularCInfFramedSphere.rotX90`. -/
lemma AnnularCInfFramedSphere.rotX90_bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    (hg_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ annularSphereLocalFramedMap4D g x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.rotX90.framing (x, v)) ∘ annularSphereLocalFramedMap4D g.rotX90 x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let u := sphereLocalCoord4D x
  have hcase : ∃ (y₀ : SphereS2) (s : ℝ), s ^ 2 = 1 ∧
      u 0 ^ 2 + (u 1 + s) ^ 2 ≠ 0 ∧
      (∀ᶠ w in 𝓝 u, rotX90Euc3CLE (sphereLocalParam4D x w) = sphereLocalParam4D y₀ (mobiusRotX_a5d s w)) := by
    by_cases hx : 0 ≤ x.1 2
    · by_cases hm : u 0 ^ 2 + (u 1 - 1) ^ 2 ≠ 0
      · have hopen : IsOpen {w : Euc 2 | w 0 ^ 2 + (w 1 - 1) ^ 2 ≠ 0} :=
          isOpen_ne.preimage (((PiLp.continuous_apply 2 _ 0).pow 2).add
            (((PiLp.continuous_apply 2 _ 1).sub continuous_const).pow 2))
        refine ⟨northPoleS2, -1, by norm_num, by simpa [sub_eq_add_neg] using hm, ?_⟩
        filter_upwards [hopen.mem_nhds hm] with w hw
        have hnp : (0 : ℝ) ≤ northPoleS2.1 2 := by simp [northPoleS2]
        simp only [sphereLocalParam4D, hx, hnp, ↓reduceIte]
        exact (rotX90_sphereParam_identities w).1 hw
      · push Not at hm
        have hu1 : u 1 = 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 1)]
        have hp : u 0 ^ 2 + (u 1 + 1) ^ 2 ≠ 0 := by rw [hu1]; positivity
        have hopen : IsOpen {w : Euc 2 | w 0 ^ 2 + (w 1 + 1) ^ 2 ≠ 0} :=
          isOpen_ne.preimage (((PiLp.continuous_apply 2 _ 0).pow 2).add
            (((PiLp.continuous_apply 2 _ 1).add continuous_const).pow 2))
        refine ⟨southPoleS2, 1, by norm_num, hp, ?_⟩
        filter_upwards [hopen.mem_nhds hp] with w hw
        have hsp : ¬ ((0 : ℝ) ≤ southPoleS2.1 2) := by simp [southPoleS2]
        simp only [sphereLocalParam4D, hx, hsp, ↓reduceIte]
        exact (rotX90_sphereParam_identities w).2.1 hw
    · have hlt : x.1 2 < 0 := not_le.mp hx
      have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp x.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      have hu1_gt : -1 < u 1 := by
        have hu1_def : u 1 = -(x.1 1 / (1 - x.1 2)) := by simp [u, sphereLocalCoord4D, hx]
        rw [hu1_def]
        have hden : 0 < 1 - x.1 2 := by linarith
        have hlt1 : x.1 1 < 1 - x.1 2 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1 + x.1 2)]
        have hdiv : x.1 1 / (1 - x.1 2) < 1 := (div_lt_one hden).mpr hlt1
        linarith
      have hp : u 0 ^ 2 + (u 1 + 1) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (u 0)]
      have hopen : IsOpen {w : Euc 2 | w 0 ^ 2 + (w 1 + 1) ^ 2 ≠ 0} :=
        isOpen_ne.preimage (((PiLp.continuous_apply 2 _ 0).pow 2).add
          (((PiLp.continuous_apply 2 _ 1).add continuous_const).pow 2))
      refine ⟨northPoleS2, 1, by norm_num, hp, ?_⟩
      filter_upwards [hopen.mem_nhds hp] with w hw
      have hnp : (0 : ℝ) ≤ northPoleS2.1 2 := by simp [northPoleS2]
      simp only [sphereLocalParam4D, hx, hnp, ↓reduceIte]
      exact (rotX90_sphereParam_identities w).2.2 hw
  rcases hcase with ⟨y₀, s, hs, hu_nz, hev_p⟩
  have hy_hit : sphereLocalParam4D y₀ (mobiusRotX_a5d s u) = (rotX90SphereS2 x).1 := by
    rw [← hev_p.self_of_nhds, sphereLocalParam4D_apply_coord]; rfl
  let pL : Euc4 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 2 = 4)
  let pR : Euc4 →L[ℝ] Euc 2 := projRight (rfl : 2 + 2 = 4)
  let eCLE : Euc4 ≃L[ℝ] (Euc 2 × Euc 2) :=
    ({ toFun := euc4ToEuc2Prod, invFun := euc2ProdToEuc4
       left_inv := euc2ProdToEuc4_euc4ToEuc2Prod, right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
       map_add' := fun a b => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
       map_smul' := fun c a => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
      Euc4 ≃ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearEquiv
  let T4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (mobiusRotX_a5d s (pL z), pR z)
  let z0 := euc2ProdToEuc4 (u, v.1)
  have hpL_mk : ∀ a b : Euc 2, pL (euc2ProdToEuc4 (a, b)) = a := fun a b => by ext i; fin_cases i <;> rfl
  have hpR_mk : ∀ a b : Euc 2, pR (euc2ProdToEuc4 (a, b)) = b := fun a b => by ext i; fin_cases i <;> rfl
  have hT4_z0 : T4 z0 = euc2ProdToEuc4 (mobiusRotX_a5d s u, v.1) := by
    dsimp only [T4, z0]; rw [hpL_mk, hpR_mk]
  obtain ⟨hm_d, hm_det⟩ := mobiusRotX_a5d_props hs u hu_nz
  have hev : (chartAt Euc4 (g.rotX90.framing (x, v)) ∘ annularSphereLocalFramedMap4D g.rotX90 x) =ᶠ[𝓝 z0]
      (chartAt Euc4 (g.framing (rotX90SphereS2 x, v)) ∘ annularSphereLocalFramedMap4D g y₀) ∘ T4 := by
    have hpre : ∀ᶠ z in 𝓝 z0, rotX90Euc3CLE (sphereLocalParam4D x (pL z)) =
        sphereLocalParam4D y₀ (mobiusRotX_a5d s (pL z)) :=
      (pL.continuous.continuousAt.tendsto.mono_right (by rw [hpL_mk])).eventually hev_p
    filter_upwards [hpre] with z hz
    change chartAt Euc4 (g.framing (rotX90SphereS2 x, v))
        (g.extMap (rotX90Euc3CLE (sphereLocalParam4D x (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.framing (rotX90SphereS2 x, v))
        (g.extMap (sphereLocalParam4D y₀ (euc4ToEuc2Prod (T4 z)).1, (euc4ToEuc2Prod (T4 z)).2))
    have hL1 : (euc4ToEuc2Prod z).1 = pL z := by ext i; fin_cases i <;> rfl
    have hR1 : (euc4ToEuc2Prod z).2 = pR z := by ext i; fin_cases i <;> rfl
    have hL2 : (euc4ToEuc2Prod (T4 z)).1 = mobiusRotX_a5d s (pL z) := by
      dsimp only [T4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hR2 : (euc4ToEuc2Prod (T4 z)).2 = pR z := by
      dsimp only [T4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hL1, hR1, hL2, hR2, hz]
  have hT4_fd : HasFDerivAt T4
      (eCLE.symm.toContinuousLinearMap.comp (((fderiv ℝ (mobiusRotX_a5d s) u).comp pL).prod pR)) z0 := by
    have h1 : HasFDerivAt (fun z : Euc4 => mobiusRotX_a5d s (pL z))
        ((fderiv ℝ (mobiusRotX_a5d s) u).comp pL) z0 := by
      have hraw := ((hpL_mk u v.1).symm ▸ hm_d.hasFDerivAt).comp z0 pL.hasFDerivAt
      rwa [hpL_mk u v.1] at hraw
    exact eCLE.symm.hasFDerivAt.comp z0 (h1.prodMk pR.hasFDerivAt)
  have hT4_bij : Function.Bijective (fderiv ℝ T4 z0) := by
    rw [hT4_fd.fderiv]
    have hm_inj : Function.Injective (fderiv ℝ (mobiusRotX_a5d s) u) := by
      have hunit : IsUnit (fderiv ℝ (mobiusRotX_a5d s) u).toLinearMap :=
        (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm_det.ne')
      exact ((Module.End.isUnit_iff _).mp hunit).1
    have hinj : Function.Injective
        (eCLE.symm.toContinuousLinearMap.comp (((fderiv ℝ (mobiusRotX_a5d s) u).comp pL).prod pR)) := by
      intro a b hEq
      have hp := congrArg eCLE hEq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hp
      have hL : pL a = pL b := hm_inj hp.1
      have hR : pR a = pR b := hp.2
      ext i; fin_cases i
      · exact congrArg (fun w : Euc 2 => w 0) hL
      · exact congrArg (fun w : Euc 2 => w 1) hL
      · exact congrArg (fun w : Euc 2 => w 0) hR
      · exact congrArg (fun w : Euc 2 => w 1) hR
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hg_diff : DifferentiableAt ℝ
      (chartAt Euc4 (g.framing (rotX90SphereS2 x, v)) ∘ annularSphereLocalFramedMap4D g y₀) (T4 z0) := by
    rw [hT4_z0]
    have hval : annularSphereLocalFramedMap4D g y₀ (euc2ProdToEuc4 (mobiusRotX_a5d s u, v.1)) =
        g.framing (rotX90SphereS2 x, v) := by
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      change g.extMap (sphereLocalParam4D y₀ (mobiusRotX_a5d s u), v.1) = _
      rw [hy_hit]; exact g.extMap_eq (rotX90SphereS2 x) v
    have hmd := (contMDiff_annularSphereLocalFramedMap4D g y₀).contMDiffAt
      (x := euc2ProdToEuc4 (mobiusRotX_a5d s u, v.1))
    have hc_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (g.framing (rotX90SphereS2 x, v)))
        (annularSphereLocalFramedMap4D g y₀ (euc2ProdToEuc4 (mobiusRotX_a5d s u, v.1))) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := g.framing (rotX90SphereS2 x, v))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (hc_md.comp _ hmd)).differentiableAt (by simp)
  rw [hev.fderiv_eq, (hg_diff.hasFDerivAt.comp z0 hT4_fd.differentiableAt.hasFDerivAt).fderiv, hT4_z0]
  exact (annularSphereLocalFramedMap4D_bijective_fderiv_of_hemisphere g hy_hit
    (hg_bij (rotX90SphereS2 x) v)).comp hT4_bij

/-- Open hemisphere neighborhood of `x₀ : SphereS2` where `sphereLocalParam4D x₀` has an explicit
smooth inverse `hemisphereInv_a5d x₀`. -/
private def hemisphereOpen_a5d (x₀ : SphereS2) : Set SphereS2 :=
  if 0 ≤ x₀.1 2 then {x : SphereS2 | -1 / 2 < x.1 2} else {x : SphereS2 | x.1 2 < 1 / 2}

private def hemisphereInv_a5d (x₀ x : SphereS2) : Euc 2 :=
  if 0 ≤ x₀.1 2 then
    WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)]
  else
    WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(x.1 1 / (1 - x.1 2))]

private lemma hemisphereOpen_a5d_props (x₀ : SphereS2) :
    IsOpen (hemisphereOpen_a5d x₀) ∧
    x₀ ∈ hemisphereOpen_a5d x₀ ∧
    ContinuousOn (hemisphereInv_a5d x₀) (hemisphereOpen_a5d x₀) ∧
    hemisphereInv_a5d x₀ x₀ = sphereLocalCoord4D x₀ ∧
    (∀ x ∈ hemisphereOpen_a5d x₀, sphereLocalParam4D x₀ (hemisphereInv_a5d x₀ x) = x.1) ∧
    (∀ u : Euc 2, ∀ _hmem : (⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ : SphereS2) ∈
      hemisphereOpen_a5d x₀,
      hemisphereInv_a5d x₀ ⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ = u) := by
  have hcont2 : Continuous (fun x : SphereS2 => x.1 2) := (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
  have hcont0 : Continuous (fun x : SphereS2 => x.1 0) := (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have hcont1 : Continuous (fun x : SphereS2 => x.1 1) := (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
  by_cases hx0 : 0 ≤ x₀.1 2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hemisphereOpen_a5d, hx0, ↓reduceIte]; exact isOpen_lt continuous_const hcont2
    · simp only [hemisphereOpen_a5d, hx0, ↓reduceIte, mem_ofPred_eq]; linarith
    · simp only [hemisphereOpen_a5d, hx0, ↓reduceIte]
      have hfun : hemisphereInv_a5d x₀ = fun x : SphereS2 =>
          WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)] := by
        funext x; simp [hemisphereInv_a5d, hx0]
      rw [hfun]
      have hd : ∀ x ∈ {x : SphereS2 | -1 / 2 < x.1 2}, 1 + x.1 2 ≠ 0 := fun x hx => by
        have : -1 / 2 < x.1 2 := hx; linarith
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      match i with
      | 0 => exact hcont0.continuousOn.div (continuousOn_const.add hcont2.continuousOn) hd
      | 1 => exact hcont1.continuousOn.div (continuousOn_const.add hcont2.continuousOn) hd
    · simp [hemisphereInv_a5d, sphereLocalCoord4D, hx0]
    · intro x hx
      simp only [hemisphereOpen_a5d, hx0, ↓reduceIte, mem_ofPred_eq] at hx
      have hd : 0 < 1 + x.1 2 := by linarith
      have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp x.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      have hst : stereoDenom (hemisphereInv_a5d x₀ x) = 2 / (1 + x.1 2) := by
        simp only [stereoDenom, hemisphereInv_a5d, hx0, ↓reduceIte, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hd.ne']; nlinarith
      refine PiLp.ext fun i => ?_; match i with
      | 0 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemispherePlus, hst]
        simp only [hemisphereInv_a5d, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        field_simp [hd.ne']
      | 1 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemispherePlus, hst]
        simp only [hemisphereInv_a5d, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hd.ne']
      | 2 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemispherePlus, hst]
        simp only [hemisphereInv_a5d, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hd.ne']; nlinarith
    · intro u _
      have hst : 0 < stereoDenom u := stereoDenom_pos u
      have h1z : 1 + (sphereS2HemispherePlus u) 2 = 2 / stereoDenom u := by
        simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp [hst.ne']; ring
      refine PiLp.ext fun i => ?_; match i with
      | 0 =>
        simp only [hemisphereInv_a5d, sphereLocalParam4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        rw [h1z]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_zero]; field_simp [hst.ne']
      | 1 =>
        simp only [hemisphereInv_a5d, sphereLocalParam4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [h1z]; simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hst.ne']
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hemisphereOpen_a5d, hx0, ↓reduceIte]; exact isOpen_lt hcont2 continuous_const
    · simp only [hemisphereOpen_a5d, hx0, ↓reduceIte, mem_ofPred_eq]; linarith
    · simp only [hemisphereOpen_a5d, hx0, ↓reduceIte]
      have hfun : hemisphereInv_a5d x₀ = fun x : SphereS2 =>
          WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(x.1 1 / (1 - x.1 2))] := by
        funext x; simp [hemisphereInv_a5d, hx0]
      rw [hfun]
      have hd : ∀ x ∈ {x : SphereS2 | x.1 2 < 1 / 2}, 1 - x.1 2 ≠ 0 := fun x hx => by
        have : x.1 2 < 1 / 2 := hx; linarith
      refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      match i with
      | 0 => exact hcont0.continuousOn.div (continuousOn_const.sub hcont2.continuousOn) hd
      | 1 => exact (hcont1.continuousOn.div (continuousOn_const.sub hcont2.continuousOn) hd).neg
    · simp [hemisphereInv_a5d, sphereLocalCoord4D, hx0]
    · intro x hx
      simp only [hemisphereOpen_a5d, hx0, ↓reduceIte, mem_ofPred_eq] at hx
      have hd : 0 < 1 - x.1 2 := by linarith
      have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp x.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      have hst : stereoDenom (WithLp.toLp 2 ![(hemisphereInv_a5d x₀ x) 0, -(hemisphereInv_a5d x₀ x) 1]) =
          2 / (1 - x.1 2) := by
        simp only [stereoDenom, hemisphereInv_a5d, hx0, ↓reduceIte, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
        field_simp [hd.ne']; nlinarith
      refine PiLp.ext fun i => ?_; match i with
      | 0 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemisphereMinusOriented,
          sphereS2HemisphereMinus, hst]
        simp only [hemisphereInv_a5d, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        field_simp [hd.ne']
      | 1 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemisphereMinusOriented,
          sphereS2HemisphereMinus, hst]
        simp only [hemisphereInv_a5d, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one,
          Matrix.cons_val_zero, neg_neg]
        field_simp [hd.ne']
      | 2 =>
        simp only [sphereLocalParam4D, hx0, ↓reduceIte, sphereS2HemisphereMinusOriented,
          sphereS2HemisphereMinus, hst]
        simp only [hemisphereInv_a5d, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
        field_simp [hd.ne']; nlinarith
    · intro u _
      have hst : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := stereoDenom_pos _
      have h1z : 1 - (sphereS2HemisphereMinusOriented u) 2 = 2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
        simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom, WithLp.ofLp_toLp,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hst.ne']; ring
      refine PiLp.ext fun i => ?_; match i with
      | 0 =>
        simp only [hemisphereInv_a5d, sphereLocalParam4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        rw [h1z]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, WithLp.ofLp_toLp,
          Matrix.cons_val_zero]; field_simp [hst.ne']
      | 1 =>
        simp only [hemisphereInv_a5d, sphereLocalParam4D, hx0, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_one]
        rw [h1z]; simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, WithLp.ofLp_toLp,
          Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hst.ne']

set_option maxHeartbeats 400000 in
/-- **Local 6D Inverse Function Theorem for Annular Framed Sphere Parallel Pushoff Persistence**:
Around any transverse intersection `(a₀, x₀)` of a `C^∞` surface `α : U → M` with `G.core`,
there are open neighborhoods `W_a ⊆ U` of `a₀`, `W_x ⊆ SphereS2` of `x₀`, and `r₀ ∈ (0, 1/4]`
such that EVERY small parallel pushoff `G.shiftFrame v ρ` (`‖v‖ < r₀`) intersects `α` in a
**UNIQUE** point `(a, x) ∈ W_a × W_x` with the **EXACT SAME `manifoldTransverseSign4D`**! -/
theorem exists_local_transverse_persistence_6d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    {α : Euc 2 → M} {U : Set (Euc 2)} (hU : IsOpen U)
    (hα_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α U)
    {a₀ : Euc 2} (ha₀ : a₀ ∈ U) {V_x : Set SphereS2} (hVx_o : IsOpen V_x) (x₀ : SphereS2) (hx₀_Vx : x₀ ∈ V_x)
    (hpt : α a₀ = G.core x₀)
    (htrans : manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D G x₀)
      a₀ (sphereLocalCoord4D x₀) ≠ 0) :
    ∃ (W_a : Set (Euc 2)) (W_x : Set SphereS2) (r₀ : ℝ),
      IsOpen W_a ∧ a₀ ∈ W_a ∧ W_a ⊆ U ∧
      IsOpen W_x ∧ x₀ ∈ W_x ∧ W_x ⊆ V_x ∧
      0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ (v : Euc 2) (_hv : ‖v‖ < r₀) (ρ : ℝ) (hρ : 0 < ρ) (hball : ‖v‖ + ρ ≤ 1),
        (∃! q : Euc 2 × SphereS2, q.1 ∈ W_a ∧ q.2 ∈ W_x ∧ α q.1 = (G.shiftFrame v ρ hρ hball).core q.2) ∧
        (∀ q : Euc 2 × SphereS2, q.1 ∈ W_a → q.2 ∈ W_x → α q.1 = (G.shiftFrame v ρ hρ hball).core q.2 →
          manifoldTransverseSign4D orient α
              (annularSphereLocalCoreMap4D (G.shiftFrame v ρ hρ hball) q.2) q.1 (sphereLocalCoord4D q.2) =
            manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D G x₀) a₀ (sphereLocalCoord4D x₀)) := by
  let e := chartAt Euc4 (α a₀)
  have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α a₀)
  have hsrc : α a₀ ∈ e.source := mem_chart_source Euc4 (α a₀)
  let u₀ : Euc 2 := sphereLocalCoord4D x₀
  let pL : Euc4 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 2 = 4)
  let pR : Euc4 →L[ℝ] Euc 2 := projRight (rfl : 2 + 2 = 4)
  have hpL_mk : ∀ a b : Euc 2, pL (euc2ProdToEuc4 (a, b)) = a := fun a b => by ext i; fin_cases i <;> rfl
  have hpR_mk : ∀ a b : Euc 2, pR (euc2ProdToEuc4 (a, b)) = b := fun a b => by ext i; fin_cases i <;> rfl
  let z₀ : Euc4 := euc2ProdToEuc4 (a₀, u₀)
  let p₀ : Euc 2 × Euc4 := (0, z₀)
  let f₁ : Euc 2 → Euc4 := e ∘ α
  let f₂ : Euc 2 × Euc 2 → Euc4 := fun q => e (G.extMap (sphereLocalParam4D x₀ q.1, q.2))
  let F : Euc 2 × Euc4 → Euc 2 × Euc4 := fun p => (p.1, f₁ (pL p.2) - f₂ (pR p.2, p.1))
  -- Open neighborhood where `α (pL z) ∈ e.source` and `G.extMap (sphereLocalParam4D x₀ (pR z), v) ∈ e.source`
  have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D x₀) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2_a5d.contDiff
  have hparam_ne : ∀ u : Euc 2, sphereLocalParam4D x₀ u ≠ 0 := fun u h0 => by
    have hn := mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere x₀ u)
    rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hG2_md : ContMDiff (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun q : Euc 2 × Euc 2 => G.extMap (sphereLocalParam4D x₀ q.1, q.2)) := by
    intro q
    exact (G.contMDiffOn_extMap.contMDiffAt
      (isOpen_annularSphereDomain.mem_nhds (x := (sphereLocalParam4D x₀ q.1, q.2)) ⟨hparam_ne q.1, trivial⟩)).comp q
      ((hparam_cd.comp contDiff_fst).prodMk contDiff_snd).contDiffAt.contMDiffAt
  have hG2_0 : G.extMap (sphereLocalParam4D x₀ u₀, 0) = α a₀ := by
    rw [hpt, sphereLocalParam4D_apply_coord]; exact G.extMap_eq x₀ ⟨0, mem_closedBall_self zero_le_one⟩
  have hf₁_open : IsOpen (U ∩ α ⁻¹' e.source) := hα_sm.continuousOn.isOpen_inter_preimage hU e.open_source
  have ha₀_src : a₀ ∈ U ∩ α ⁻¹' e.source := ⟨ha₀, hsrc⟩
  have hf₁_sm : ContDiffOn ℝ ∞ f₁ (U ∩ α ⁻¹' e.source) := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_of_mem_maximalAtlas he_max).comp (hα_sm.mono Set.inter_subset_left) (fun _ h => h.2))
  have hf₂_open : IsOpen ((fun q : Euc 2 × Euc 2 => G.extMap (sphereLocalParam4D x₀ q.1, q.2)) ⁻¹' e.source) :=
    e.open_source.preimage hG2_md.continuous
  have hu₀_src : (u₀, (0 : Euc 2)) ∈ (fun q : Euc 2 × Euc 2 => G.extMap (sphereLocalParam4D x₀ q.1, q.2)) ⁻¹' e.source := by
    show G.extMap (sphereLocalParam4D x₀ u₀, 0) ∈ e.source; rw [hG2_0]; exact hsrc
  have hf₂_sm : ContDiffOn ℝ ∞ f₂
      ((fun q : Euc 2 × Euc 2 => G.extMap (sphereLocalParam4D x₀ q.1, q.2)) ⁻¹' e.source) :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas he_max).comp hG2_md.contMDiffOn (fun _ h => h))
  have hF_cd : ContDiffAt ℝ ∞ F p₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun p : Euc 2 × Euc4 => f₁ (pL p.2)) p₀ :=
      ContDiffAt.comp (g := f₁) (f := fun p : Euc 2 × Euc4 => pL p.2) p₀
        (hf₁_sm.contDiffAt (hf₁_open.mem_nhds (by show pL z₀ ∈ _; rwa [hpL_mk])))
        (pL.contDiff.comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun p : Euc 2 × Euc4 => f₂ (pR p.2, p.1)) p₀ :=
      ContDiffAt.comp (g := f₂) (f := fun p : Euc 2 × Euc4 => (pR p.2, p.1)) p₀
        (hf₂_sm.contDiffAt (hf₂_open.mem_nhds (by simpa [p₀, z₀, hpR_mk] using hu₀_src)))
        ((pR.contDiff.comp contDiff_snd).prodMk contDiff_fst).contDiffAt
    exact contDiffAt_fst.prodMk (h1.sub h2)
  -- Explicit derivative of `F` at `p₀` and invertibility via `htrans`!
  let L₁ : Euc 2 →L[ℝ] Euc4 := fderiv ℝ f₁ a₀
  let L₂ : (Euc 2 × Euc 2) →L[ℝ] Euc4 := fderiv ℝ f₂ (u₀, 0)
  let L_core : Euc 2 →L[ℝ] Euc4 := L₂.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
  let L_v : Euc 2 →L[ℝ] Euc4 := -(L₂.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))
  have hLcore_eq : L_core = fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G x₀) u₀ := by
    have hfun : (e ∘ annularSphereLocalCoreMap4D G x₀) = f₂ ∘ (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) := rfl
    rw [hfun]
    exact (((hf₂_sm.contDiffAt (hf₂_open.mem_nhds hu₀_src)).differentiableAt (by simp)).hasFDerivAt.comp u₀
      (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).hasFDerivAt).fderiv.symm
  let L_z : Euc4 →L[ℝ] Euc4 := L₁.comp pL - L_core.comp pR
  have hLz_bij : Function.Bijective L_z := by
    have hts_ne : transverseSign (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ annularSphereLocalCoreMap4D G x₀) a₀ u₀ ≠ 0 := by
      dsimp only [manifoldTransverseSign4D] at htrans; exact right_ne_zero_of_mul htrans
    have hdet_ne : LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (e ∘ α)
        (e ∘ annularSphereLocalCoreMap4D G x₀) a₀ u₀).toLinearMap ≠ 0 := by
      intro h0; unfold transverseSign at hts_ne; simp [h0] at hts_ne
    have htd_bij : Function.Bijective (transverseDiffMap (rfl : 2 + 2 = 4) (e ∘ α)
        (e ∘ annularSphereLocalCoreMap4D G x₀) a₀ u₀) :=
      (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne))
    let flipR : Euc4 ≃L[ℝ] Euc4 :=
      ({ toFun := fun z => WithLp.toLp 2 ![z 0, z 1, -z 2, -z 3]
         invFun := fun z => WithLp.toLp 2 ![z 0, z 1, -z 2, -z 3]
         left_inv := fun z => by ext i; fin_cases i <;> simp
         right_inv := fun z => by ext i; fin_cases i <;> simp
         map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
         map_smul' := fun c a => by ext i; fin_cases i <;> (simp; try ring) } :
        Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv
    have hLz_eq : L_z = (transverseDiffMap (rfl : 2 + 2 = 4) (e ∘ α)
        (e ∘ annularSphereLocalCoreMap4D G x₀) a₀ u₀).comp flipR.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext; intro w
      have hL : pL (flipR w) = pL w := by ext i; fin_cases i <;> rfl
      have hR : pR (flipR w) = -(pR w) := by ext i; fin_cases i <;> rfl
      change L₁ (pL w) - L_core (pR w) = L₁ (pL (flipR w)) + (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G x₀) u₀) (pR (flipR w))
      rw [hL, hR, map_neg, ← hLcore_eq, sub_eq_add_neg]
    rw [hLz_eq]; exact htd_bij.comp flipR.bijective
  let L_z_equiv : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L_z.toLinearMap hLz_bij).toContinuousLinearEquiv
  let DF_cle : (Euc 2 × Euc4) ≃L[ℝ] (Euc 2 × Euc4) :=
    ({ toFun := fun q => (q.1, L_v q.1 + L_z q.2)
       invFun := fun q => (q.1, L_z_equiv.symm (q.2 - L_v q.1))
       left_inv := fun q => Prod.ext rfl (by
         change L_z_equiv.symm ((L_v q.1 + L_z_equiv q.2) - L_v q.1) = q.2
         rw [add_sub_cancel_left, L_z_equiv.symm_apply_apply])
       right_inv := fun q => Prod.ext rfl (by
         change L_v q.1 + L_z_equiv (L_z_equiv.symm (q.2 - L_v q.1)) = q.2
         rw [L_z_equiv.apply_symm_apply, add_sub_cancel])
       map_add' := fun a b => Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
       map_smul' := fun c a => Prod.ext rfl (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]) } :
      (Euc 2 × Euc4) ≃ₗ[ℝ] (Euc 2 × Euc4)).toContinuousLinearEquiv
  have hF_fd : HasFDerivAt F DF_cle.toContinuousLinearMap p₀ := by
    have h1_raw := ((hpL_mk a₀ u₀).symm ▸
      ((hf₁_sm.contDiffAt (hf₁_open.mem_nhds ha₀_src)).differentiableAt (by simp)).hasFDerivAt).comp p₀
        (pL.comp (ContinuousLinearMap.snd ℝ (Euc 2) Euc4)).hasFDerivAt
    have h1 : HasFDerivAt (fun p : Euc 2 × Euc4 => f₁ (pL p.2))
        (L₁.comp (pL.comp (ContinuousLinearMap.snd ℝ (Euc 2) Euc4))) p₀ := by
      dsimp only [p₀, z₀] at h1_raw ⊢; rwa [hpL_mk a₀ u₀] at h1_raw
    let g2L : (Euc 2 × Euc4) →L[ℝ] (Euc 2 × Euc 2) :=
      (pR.comp (ContinuousLinearMap.snd ℝ (Euc 2) Euc4)).prod (ContinuousLinearMap.fst ℝ (Euc 2) Euc4)
    have hg2_0 : g2L p₀ = (u₀, 0) := Prod.ext (hpR_mk a₀ u₀) rfl
    have h2_raw := (hg2_0.symm ▸
      ((hf₂_sm.contDiffAt (hf₂_open.mem_nhds hu₀_src)).differentiableAt (by simp)).hasFDerivAt).comp p₀ g2L.hasFDerivAt
    have h2 : HasFDerivAt (fun p : Euc 2 × Euc4 => f₂ (pR p.2, p.1)) (L₂.comp g2L) p₀ := by
      rwa [hg2_0] at h2_raw
    refine ((ContinuousLinearMap.fst ℝ (Euc 2) Euc4).hasFDerivAt.prodMk (h1.sub h2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro q
    change (q.1, L₁ (pL q.2) - L₂ (pR q.2, q.1)) = (q.1, L_v q.1 + L_z q.2)
    refine Prod.ext rfl ?_
    change L₁ (pL q.2) - L₂ (pR q.2, q.1) = -(L₂ (0, q.1)) + (L₁ (pL q.2) - L₂ (pR q.2, 0))
    have hsplit : (pR q.2, q.1) = (pR q.2, (0 : Euc 2)) + ((0 : Euc 2), q.1) := by ext <;> simp
    conv_lhs => rw [hsplit, map_add]
    abel
  let H := hF_cd.toOpenPartialHomeomorph F hF_fd (by simp)
  have hp₀_H : p₀ ∈ H.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_fd (by simp)
  have hH_coe : ∀ q, H q = F q := fun q => congrFun (hF_cd.toOpenPartialHomeomorph_coe hF_fd (by simp)) q
  -- Continuity of `transverseDiffMap` determinant + `chartSign` near `p₀`!
  let detFn : Euc 2 × Euc4 → ℝ := fun p =>
    LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) f₁ (fun u => f₂ (u, p.1)) (pL p.2) (pR p.2)).toLinearMap
  have hdet_cont : ContinuousAt detFn p₀ := by
    let B4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    have hdet_eq : detFn = fun p => Matrix.det (LinearMap.toMatrix B4 B4
        (transverseDiffMap (rfl : 2 + 2 = 4) f₁ (fun u => f₂ (u, p.1)) (pL p.2) (pR p.2)).toLinearMap) := by
      funext p; exact (LinearMap.det_toMatrix B4 _).symm
    let O_prod : Set (Euc 2 × Euc4) :=
      (fun p : Euc 2 × Euc4 => pL p.2) ⁻¹' (U ∩ α ⁻¹' e.source) ∩
      (fun p : Euc 2 × Euc4 => (pR p.2, p.1)) ⁻¹'
        ((fun q : Euc 2 × Euc 2 => G.extMap (sphereLocalParam4D x₀ q.1, q.2)) ⁻¹' e.source)
    have hO_prod : IsOpen O_prod :=
      (hf₁_open.preimage (pL.continuous.comp continuous_snd)).inter
        (hf₂_open.preimage ((pR.continuous.comp continuous_snd).prodMk continuous_fst))
    have hp₀_O : p₀ ∈ O_prod := ⟨by change pL z₀ ∈ U ∩ α ⁻¹' e.source; rwa [hpL_mk],
      by simpa [O_prod, p₀, z₀, hpR_mk] using hu₀_src⟩
    have hf₁_fd_cont : ContinuousAt (fun p : Euc 2 × Euc4 => fderiv ℝ f₁ (pL p.2)) p₀ :=
      ((hf₁_sm.fderiv_of_isOpen hf₁_open (m := 0) (by simp)).continuousOn.continuousAt
        (hf₁_open.mem_nhds (by rwa [hpL_mk]))).comp (pL.continuous.comp continuous_snd).continuousAt
    have hf₂_fd_cont : ContinuousAt (fun p : Euc 2 × Euc4 => fderiv ℝ f₂ (pR p.2, p.1)) p₀ :=
      ((hf₂_sm.fderiv_of_isOpen hf₂_open (m := 0) (by simp)).continuousOn.continuousAt
        (hf₂_open.mem_nhds (by simpa [p₀, z₀, hpR_mk] using hu₀_src))).comp
        ((pR.continuous.comp continuous_snd).prodMk continuous_fst).continuousAt
    have htd_ev : (fun p : Euc 2 × Euc4 =>
        transverseDiffMap (rfl : 2 + 2 = 4) f₁ (fun u => f₂ (u, p.1)) (pL p.2) (pR p.2)) =ᶠ[𝓝 p₀]
        fun p => (fderiv ℝ f₁ (pL p.2)).comp pL +
          ((fderiv ℝ f₂ (pR p.2, p.1)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).comp pR := by
      filter_upwards [hO_prod.mem_nhds hp₀_O] with p hp
      have hfd2 : fderiv ℝ (fun u : Euc 2 => f₂ (u, p.1)) (pR p.2) =
          (fderiv ℝ f₂ (pR p.2, p.1)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) := by
        have hcomp : HasFDerivAt (fun u : Euc 2 => f₂ (u, p.1))
            ((fderiv ℝ f₂ (pR p.2, p.1)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) (pR p.2) :=
          (HasFDerivAt.comp (g := f₂) (f := fun u : Euc 2 => (u, p.1)) (pR p.2)
            ((hf₂_sm.contDiffAt (hf₂_open.mem_nhds hp.2)).differentiableAt (by simp)).hasFDerivAt
            ((hasFDerivAt_id (pR p.2)).prodMk (hasFDerivAt_const p.1 (pR p.2)))).congr_fderiv
              (by apply ContinuousLinearMap.ext; intro w; rfl)
        exact hcomp.fderiv
      unfold transverseDiffMap; rw [hfd2]
    have htd_cont : ContinuousAt (fun p : Euc 2 × Euc4 =>
        transverseDiffMap (rfl : 2 + 2 = 4) f₁ (fun u => f₂ (u, p.1)) (pL p.2) (pR p.2)) p₀ := by
      refine ContinuousAt.congr ?_ htd_ev.symm
      have hcompL : Continuous (fun L : Euc 2 →L[ℝ] Euc4 => L.comp pL) :=
        (ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip pL |>.continuous
      have hcompInl : Continuous (fun L : (Euc 2 × Euc 2) →L[ℝ] Euc4 =>
          (L.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).comp pR) :=
        ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip pR).continuous.comp
          (((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) Euc4).flip
            (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).continuous)
      exact (hcompL.continuousAt.comp hf₁_fd_cont).add (hcompInl.continuousAt.comp hf₂_fd_cont)
    rw [hdet_eq]
    have hdet_clm : Continuous (fun L : Euc4 →L[ℝ] Euc4 => Matrix.det (LinearMap.toMatrix B4 B4 L.toLinearMap)) := by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      have hentry : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.toMatrix B4 B4 L.toLinearMap i j) =
          fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ j) i := by
        funext L; simp [LinearMap.toMatrix_apply, B4, EuclideanSpace.basisFun_repr]
      rw [hentry]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.basisFun (Fin 4) ℝ j)).continuous
    exact hdet_clm.continuousAt.comp htd_cont
  -- Sign preservation open set around `p₀`:
  have hdet0_ne : detFn p₀ ≠ 0 := by
    have hts_ne : transverseSign (rfl : 2 + 2 = 4) f₁ (e ∘ annularSphereLocalCoreMap4D G x₀) a₀ u₀ ≠ 0 := by
      dsimp only [manifoldTransverseSign4D] at htrans; exact right_ne_zero_of_mul htrans
    intro h0
    have hEq : detFn p₀ = LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) f₁
        (e ∘ annularSphereLocalCoreMap4D G x₀) a₀ u₀).toLinearMap := by
      dsimp only [detFn, p₀, z₀]; rw [hpL_mk, hpR_mk]; rfl
    rw [hEq] at h0; unfold transverseSign at hts_ne; simp [h0] at hts_ne
  have hsgn_nhds : ∀ᶠ p in 𝓝 p₀,
      transverseSign (rfl : 2 + 2 = 4) f₁ (fun u => f₂ (u, p.1)) (pL p.2) (pR p.2) =
        transverseSign (rfl : 2 + 2 = 4) f₁ (e ∘ annularSphereLocalCoreMap4D G x₀) a₀ u₀ := by
    have hEq0 : detFn p₀ = LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) f₁
        (e ∘ annularSphereLocalCoreMap4D G x₀) a₀ u₀).toLinearMap := by
      dsimp only [detFn, p₀, z₀]; rw [hpL_mk, hpR_mk]; rfl
    rcases lt_or_gt_of_ne hdet0_ne with hneg | hpos
    · filter_upwards [hdet_cont.eventually (isOpen_Iio.mem_nhds hneg)] with p hp
      unfold transverseSign
      have h1 : ¬ (0 < detFn p) := not_lt.mpr hp.le
      have h2 : ¬ (0 < detFn p₀) := not_lt.mpr hneg.le
      rw [← hEq0]
      change (if 0 < detFn p then 1 else if detFn p < 0 then -1 else 0) =
        if 0 < detFn p₀ then 1 else if detFn p₀ < 0 then -1 else 0
      simp only [h1, hp, h2, hneg, ↓reduceIte]
    · filter_upwards [hdet_cont.eventually (isOpen_Ioi.mem_nhds hpos)] with p hp
      unfold transverseSign
      rw [← hEq0]
      change (if 0 < detFn p then 1 else if detFn p < 0 then -1 else 0) =
        if 0 < detFn p₀ then 1 else if detFn p₀ < 0 then -1 else 0
      simp only [hp, hpos, ↓reduceIte]
  -- Combine all open neighborhoods into product box `ball 0 r₁ × (W_a × W_u)`!
  obtain ⟨hHopen, hx₀_Hopen, hHinv_cont, hHinv_x₀, hHinv_left, hHinv_right⟩ := hemisphereOpen_a5d_props x₀
  have hcs_nhds : ∀ᶠ a in 𝓝 a₀, orient.chartSign e (α a) = orient.chartSign e (α a₀) :=
    (hα_sm.continuousOn.continuousAt (hU.mem_nhds ha₀)).eventually
      (orient.chartSign_locallyConstant e he_max (α a₀) hsrc)
  let mapS2 : Euc 2 × Euc4 → SphereS2 := fun p =>
    ⟨sphereLocalParam4D x₀ (pR p.2), sphereLocalParam4D_mem_sphere x₀ (pR p.2)⟩
  have hGood_nhds : ∀ᶠ p in 𝓝 p₀,
      p ∈ H.source ∧
      pL p.2 ∈ U ∧ α (pL p.2) ∈ e.source ∧
      orient.chartSign e (α (pL p.2)) = orient.chartSign e (α a₀) ∧
      G.extMap (sphereLocalParam4D x₀ (pR p.2), p.1) ∈ e.source ∧
      mapS2 p ∈ hemisphereOpen_a5d x₀ ∩ V_x ∧
      transverseSign (rfl : 2 + 2 = 4) f₁ (fun u => f₂ (u, p.1)) (pL p.2) (pR p.2) =
        transverseSign (rfl : 2 + 2 = 4) f₁ (e ∘ annularSphereLocalCoreMap4D G x₀) a₀ u₀ := by
    have h1 : ∀ᶠ p in 𝓝 p₀, p ∈ H.source := H.open_source.mem_nhds hp₀_H
    have h2 : ∀ᶠ p in 𝓝 p₀, pL p.2 ∈ U ∧ α (pL p.2) ∈ e.source :=
      (hf₁_open.preimage (pL.continuous.comp continuous_snd)).mem_nhds
        (by change pL z₀ ∈ U ∩ α ⁻¹' e.source; rwa [hpL_mk])
    have hpL0 : (pL ∘ Prod.snd) p₀ = a₀ := hpL_mk a₀ u₀
    have h3 : ∀ᶠ p in 𝓝 p₀, orient.chartSign e (α (pL p.2)) = orient.chartSign e (α a₀) :=
      ((pL.continuous.comp continuous_snd).continuousAt.tendsto.mono_right (by rw [hpL0])).eventually hcs_nhds
    have h4 : ∀ᶠ p in 𝓝 p₀, G.extMap (sphereLocalParam4D x₀ (pR p.2), p.1) ∈ e.source :=
      (hf₂_open.preimage ((pR.continuous.comp continuous_snd).prodMk continuous_fst)).mem_nhds
        (by simpa [p₀, z₀, hpR_mk] using hu₀_src)
    have hcont5 : Continuous mapS2 :=
      Continuous.subtype_mk (hparam_cd.continuous.comp (pR.continuous.comp continuous_snd))
        (fun p => sphereLocalParam4D_mem_sphere x₀ (pR p.2))
    have hp₀_5 : mapS2 p₀ ∈ hemisphereOpen_a5d x₀ ∩ V_x := by
      have hEq : mapS2 p₀ = x₀ := Subtype.ext (by
        change sphereLocalParam4D x₀ (pR z₀) = x₀.1
        rw [hpR_mk]; exact sphereLocalParam4D_apply_coord x₀)
      rw [hEq]; exact ⟨hx₀_Hopen, hx₀_Vx⟩
    have h5 : ∀ᶠ p in 𝓝 p₀, mapS2 p ∈ hemisphereOpen_a5d x₀ ∩ V_x :=
      ((hHopen.inter hVx_o).preimage hcont5).mem_nhds hp₀_5
    filter_upwards [h1, h2, h3, h4, h5, hsgn_nhds] with p h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2.1, h2.2, h3, h4, h5, h6⟩
  rcases Metric.mem_nhds_iff.mp hGood_nhds with ⟨δ, hδ_pos, hδ_sub⟩
  let r₁ : ℝ := min (δ / 2) (1 / 4)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hδ_pos) (by norm_num)
  let W_a : Set (Euc 2) := Metric.ball a₀ (δ / 2)
  let W_u : Set (Euc 2) := Metric.ball u₀ (δ / 2)
  let W_x : Set SphereS2 := hemisphereOpen_a5d x₀ ∩ hemisphereInv_a5d x₀ ⁻¹' W_u
  have hWa_open : IsOpen W_a := Metric.isOpen_ball
  have ha₀_Wa : a₀ ∈ W_a := Metric.mem_ball_self (half_pos hδ_pos)
  have hWx_open : IsOpen W_x := hHinv_cont.isOpen_inter_preimage hHopen Metric.isOpen_ball
  have hx₀_Wx : x₀ ∈ W_x := ⟨hx₀_Hopen, by show hemisphereInv_a5d x₀ x₀ ∈ W_u; rw [hHinv_x₀]; exact Metric.mem_ball_self (half_pos hδ_pos)⟩
  have hbox_sub : ∀ v ∈ Metric.ball (0 : Euc 2) r₁, ∀ a ∈ W_a, ∀ u ∈ W_u,
      (v, euc2ProdToEuc4 (a, u)) ∈ Metric.ball p₀ δ := fun v hv a ha u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_lt_of_le (Metric.mem_ball.mp hv) (le_trans (min_le_left _ _) (by linarith)), ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖euc2ProdToEuc4 (a, u) - z₀‖ ^ 2 = ‖a - a₀‖ ^ 2 + ‖u - u₀‖ ^ 2 := by
      have h1 : euc2ProdToEuc4 (a, u) 0 = a 0 ∧ euc2ProdToEuc4 (a, u) 1 = a 1 ∧
          euc2ProdToEuc4 (a, u) 2 = u 0 ∧ euc2ProdToEuc4 (a, u) 3 = u 1 := ⟨rfl, rfl, rfl, rfl⟩
      have h2 : z₀ 0 = a₀ 0 ∧ z₀ 1 = a₀ 1 ∧ z₀ 2 = u₀ 0 ∧ z₀ 3 = u₀ 1 := ⟨rfl, rfl, rfl, rfl⟩
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
        h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]; ring
    have ha' : ‖a - a₀‖ < δ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp ha
    have hu' : ‖u - u₀‖ < δ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
    have hlt : ‖euc2ProdToEuc4 (a, u) - z₀‖ ^ 2 < δ ^ 2 := by nlinarith [norm_nonneg (a - a₀), norm_nonneg (u - u₀)]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, u) - z₀)]
  have hWa_sub : W_a ⊆ U := fun a ha => by
    have hm := hδ_sub (hbox_sub 0 (Metric.mem_ball_self hr₁_pos) a ha u₀ (Metric.mem_ball_self (half_pos hδ_pos)))
    have := hm.2.1; rwa [hpL_mk] at this
  have hWx_sub : W_x ⊆ V_x := fun x hx => by
    have hm := hδ_sub (hbox_sub 0 (Metric.mem_ball_self hr₁_pos) a₀ ha₀_Wa (hemisphereInv_a5d x₀ x) hx.2)
    have hmem := hm.2.2.2.2.2.1.2
    have hEq : mapS2 (0, euc2ProdToEuc4 (a₀, hemisphereInv_a5d x₀ x)) = x := Subtype.ext (by
      change sphereLocalParam4D x₀ (pR (euc2ProdToEuc4 (a₀, hemisphereInv_a5d x₀ x))) = x.1
      rw [hpR_mk]; exact hHinv_left x hx.1)
    rwa [hEq] at hmem
  -- Choose `r₀ ∈ (0, r₁]` so `H.symm (v, 0)` lands inside `ball 0 r₁ ×ˢ (euc2ProdToEuc4 '' (W_a ×ˢ W_u))`!
  have hF0 : F p₀ = ((0 : Euc 2), (0 : Euc4)) := Prod.ext rfl (by
    change f₁ (pL z₀) - f₂ (pR z₀, 0) = 0
    rw [hpL_mk, hpR_mk]
    change e (α a₀) - e (G.extMap (sphereLocalParam4D x₀ u₀, 0)) = 0
    rw [hG2_0, sub_self])
  have h00_tgt : ((0 : Euc 2), (0 : Euc4)) ∈ H.target := by
    rw [← hF0, ← hH_coe p₀]; exact H.map_source hp₀_H
  let B_box : Set (Euc 2 × Euc4) := {p | ‖p.1‖ < r₁ ∧ pL p.2 ∈ W_a ∧ pR p.2 ∈ W_u}
  have hBbox_open : IsOpen B_box :=
    (isOpen_lt continuous_norm continuous_const).preimage continuous_fst |>.inter
      ((hWa_open.preimage (pL.continuous.comp continuous_snd)).inter
        (Metric.isOpen_ball.preimage (pR.continuous.comp continuous_snd)))
  have hp₀_Bbox : p₀ ∈ B_box := ⟨by change ‖(0 : Euc 2)‖ < r₁; simpa using hr₁_pos,
    by rwa [hpL_mk], by rw [hpR_mk]; exact Metric.mem_ball_self (half_pos hδ_pos)⟩
  have hsymm_00 : H.symm ((0 : Euc 2), (0 : Euc4)) = p₀ := by
    rw [← hF0, ← hH_coe p₀]; exact H.left_inv hp₀_H
  have hv_open : IsOpen {v : Euc 2 | ‖v‖ < r₁ ∧ (v, (0 : Euc4)) ∈ H.target ∧ H.symm (v, 0) ∈ B_box} := by
    have h1 : IsOpen {v : Euc 2 | (v, (0 : Euc4)) ∈ H.target} :=
      H.open_target.preimage (continuous_id.prodMk continuous_const)
    have h2 : ContinuousOn (fun v : Euc 2 => H.symm (v, (0 : Euc4))) {v | (v, (0 : Euc4)) ∈ H.target} :=
      H.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => h)
    have h3 : IsOpen ({v : Euc 2 | (v, (0 : Euc4)) ∈ H.target} ∩
        (fun v : Euc 2 => H.symm (v, (0 : Euc4))) ⁻¹' B_box) := h2.isOpen_inter_preimage h1 hBbox_open
    have hEq : {v : Euc 2 | ‖v‖ < r₁ ∧ (v, (0 : Euc4)) ∈ H.target ∧ H.symm (v, 0) ∈ B_box} =
        {v : Euc 2 | ‖v‖ < r₁} ∩ ({v : Euc 2 | (v, (0 : Euc4)) ∈ H.target} ∩
          (fun v : Euc 2 => H.symm (v, (0 : Euc4))) ⁻¹' B_box) := rfl
    rw [hEq]
    exact (isOpen_lt continuous_norm continuous_const).inter h3
  have h0_in : (0 : Euc 2) ∈ {v : Euc 2 | ‖v‖ < r₁ ∧ (v, (0 : Euc4)) ∈ H.target ∧ H.symm (v, 0) ∈ B_box} :=
    ⟨by simpa using hr₁_pos, h00_tgt, by rw [hsymm_00]; exact hp₀_Bbox⟩
  rcases Metric.isOpen_iff.mp hv_open 0 h0_in with ⟨r₀_raw, hr₀_raw_pos, hr₀_sub⟩
  let r₀ : ℝ := min r₀_raw r₁
  have hr₀_pos : 0 < r₀ := lt_min hr₀_raw_pos hr₁_pos
  have hr₀_le : r₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨W_a, W_x, r₀, hWa_open, ha₀_Wa, hWa_sub, hWx_open, hx₀_Wx, hWx_sub, hr₀_pos, hr₀_le, ?_⟩
  intro v hv ρ hρ hball
  have hv_mem := hr₀_sub (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using lt_of_lt_of_le hv (min_le_left _ _)))
  have hcore_eq : ∀ x : SphereS2, (G.shiftFrame v ρ hρ hball).core x = G.extMap (x.1, v) := fun x => by
    change G.framing (x, ⟨v + ρ • 0, _⟩) = G.extMap (x.1, v)
    rw [← G.extMap_eq x ⟨v + ρ • 0, _⟩]; simp
  constructor
  · -- Existence & uniqueness from `H.symm (v, 0)`!
    let q_sol := H.symm (v, (0 : Euc4))
    have hq_box : q_sol ∈ B_box := hv_mem.2.2
    have hFq : F q_sol = (v, (0 : Euc4)) := by rw [← hH_coe q_sol]; exact H.right_inv hv_mem.2.1
    have hq_v : q_sol.1 = v := congrArg Prod.fst hFq
    have hq_diff0 : f₁ (pL q_sol.2) - f₂ (pR q_sol.2, v) = 0 := by
      have h : f₁ (pL q_sol.2) - f₂ (pR q_sol.2, q_sol.1) = 0 := congrArg Prod.snd hFq
      rwa [hq_v] at h
    let a_sol : Euc 2 := pL q_sol.2
    let u_sol : Euc 2 := pR q_sol.2
    have hq_eq : q_sol = (v, euc2ProdToEuc4 (a_sol, u_sol)) :=
      Prod.ext hq_v (by ext i; fin_cases i <;> rfl)
    have hgood := hδ_sub (hbox_sub v (mem_ball_zero_iff.mpr hv_mem.1) a_sol hq_box.2.1 u_sol hq_box.2.2)
    rw [← hq_eq] at hgood
    let x_sol : SphereS2 := ⟨sphereLocalParam4D x₀ u_sol, sphereLocalParam4D_mem_sphere x₀ u_sol⟩
    have hx_sol_Wx : x_sol ∈ W_x :=
      ⟨hgood.2.2.2.2.2.1.1, by show hemisphereInv_a5d x₀ x_sol ∈ W_u; rw [hHinv_right u_sol hgood.2.2.2.2.2.1.1]; exact hq_box.2.2⟩
    have hhit : α a_sol = (G.shiftFrame v ρ hρ hball).core x_sol := by
      rw [hcore_eq x_sol]
      have he_eq : e (α a_sol) = e (G.extMap (x_sol.1, v)) := sub_eq_zero.mp hq_diff0
      have h1 : α a_sol ∈ e.source := hgood.2.2.1
      have h2 : G.extMap (x_sol.1, v) ∈ e.source := by
        have := hgood.2.2.2.2.1; rwa [hq_v] at this
      exact e.injOn h1 h2 he_eq
    refine ⟨(a_sol, x_sol), ⟨hq_box.2.1, hx_sol_Wx, hhit⟩, ?_⟩
    rintro ⟨a, x⟩ ⟨ha_W, hx_W, hax⟩
    let u := hemisphereInv_a5d x₀ x
    have hu_W : u ∈ W_u := hx_W.2
    have hpx : sphereLocalParam4D x₀ u = x.1 := hHinv_left x hx_W.1
    let q' : Euc 2 × Euc4 := (v, euc2ProdToEuc4 (a, u))
    have hq'_good := hδ_sub (hbox_sub v (mem_ball_zero_iff.mpr hv_mem.1) a ha_W u hu_W)
    have hFq' : F q' = (v, (0 : Euc4)) := Prod.ext rfl (by
      change e (α (pL (euc2ProdToEuc4 (a, u)))) - e (G.extMap (sphereLocalParam4D x₀ (pR (euc2ProdToEuc4 (a, u))), v)) = 0
      rw [hpL_mk, hpR_mk, hpx, ← hcore_eq x, hax, sub_self])
    have hq'_eq : q' = q_sol := by
      have h1 : H q' = (v, (0 : Euc4)) := (hH_coe q').trans hFq'
      calc q' = H.symm (H q') := (H.left_inv hq'_good.1).symm
        _ = H.symm (v, 0) := by rw [h1]
    have ha_eq : a = a_sol := by
      have := congrArg (fun p : Euc 2 × Euc4 => pL p.2) hq'_eq
      simpa [q', a_sol, hpL_mk] using this
    have hu_eq : u = u_sol := by
      have := congrArg (fun p : Euc 2 × Euc4 => pR p.2) hq'_eq
      simpa [q', u_sol, hpR_mk] using this
    exact Prod.ext ha_eq (Subtype.ext (by rw [← hpx, hu_eq]))
  · -- Exact `manifoldTransverseSign4D` equality!
    rintro ⟨a, x⟩ ha_W hx_W hax
    let u := hemisphereInv_a5d x₀ x
    have hu_W : u ∈ W_u := hx_W.2
    have hpx : sphereLocalParam4D x₀ u = x.1 := hHinv_left x hx_W.1
    have hgood := hδ_sub (hbox_sub v (mem_ball_zero_iff.mpr hv_mem.1) a ha_W u hu_W)
    rw [← manifoldTransverseSign4D_annular_invariant_right orient (G.shiftFrame v ρ hρ hball) hpx]
    have hα_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α a := hα_sm.contMDiffAt (hU.mem_nhds (hWa_sub ha_W))
    have hG_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (annularSphereLocalCoreMap4D (G.shiftFrame v ρ hρ hball) x₀) u :=
      (contMDiff_annularSphereLocalCoreMap4D (G.shiftFrame v ρ hρ hball) x₀).contMDiffAt
    have hax_u : α a = annularSphereLocalCoreMap4D (G.shiftFrame v ρ hρ hball) x₀ u := by
      rw [hax, hcore_eq x]
      change G.extMap (x.1, v) = G.extMap (sphereLocalParam4D x₀ u, v + ρ • 0)
      rw [hpx]; simp
    have ha_src : α a ∈ e.source := by have := hgood.2.2.1; rwa [hpL_mk] at this
    let orient4 : SmoothOrientation 4 M :=
      { chartSign := orient.chartSign
        chartSign_eq_pm_one := orient.chartSign_eq_pm_one
        chartSign_compat := orient.chartSign_compat
        chartSign_locallyConstant := orient.chartSign_locallyConstant }
    change manifoldTransverseSign orient4 (rfl : 2 + 2 = 4) α
      (annularSphereLocalCoreMap4D (G.shiftFrame v ρ hρ hball) x₀) a u = _
    rw [manifoldTransverseSign_eq_of_chart orient4 (rfl : 2 + 2 = 4) hα_at hG_at hax_u he_max ha_src]
    have hcs_eq : orient.chartSign e (α a) = orient.chartSign e (α a₀) := by
      have := hgood.2.2.2.1; rwa [hpL_mk] at this
    have hts_eq : transverseSign (rfl : 2 + 2 = 4) (e ∘ α)
        (e ∘ annularSphereLocalCoreMap4D (G.shiftFrame v ρ hρ hball) x₀) a u =
        transverseSign (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ annularSphereLocalCoreMap4D G x₀) a₀ u₀ := by
      have hfun : (e ∘ annularSphereLocalCoreMap4D (G.shiftFrame v ρ hρ hball) x₀) = fun w => f₂ (w, v) := by
        funext w; change e (G.extMap (sphereLocalParam4D x₀ w, v + ρ • 0)) = e (G.extMap (sphereLocalParam4D x₀ w, v))
        simp
      rw [hfun]
      have := hgood.2.2.2.2.2.2
      rwa [hpL_mk, hpR_mk] at this
    dsimp only [orient4]
    rw [hcs_eq, hts_eq]
    rfl

/-- **Opposite-Sign Parallel Pushoff Pair for ANY Embedded `AnnularCInfFramedSphere`
(`exists_oppositeSign_annular_parallelPushoff_pair_4d`)**:
Upgrades `exists_oppositeSign_parallelPushoff_cinfPair_4d` to arbitrary (possibly NON-nullhomotopic!)
`G : AnnularCInfFramedSphere M K`: returns explicit fiber shifts `v₁, v₂ ∈ Euc 2` and radius `r₀ > 0`
so `gPos := G.shiftFrame v₁ r₀` and `gNeg := (G.shiftFrame v₂ r₀).reverseOrientZ` are disjoint,
injective, preserve `bijective_fderiv`, avoid closed sets `S_other r`, AND satisfy exact opposite-sign
algebraic cancellation `∑(gPos ∩ T b) + ∑(gNeg ∩ T b) = 0` for every transverse sphere `T b`! -/
theorem exists_oppositeSign_annular_parallelPushoff_pair_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} (G : AnnularCInfFramedSphere M K)
    (hG_inj : Function.Injective G.framing)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    {k : ℕ} (S_other : Fin k → Set M)
    (hS_closed : ∀ r, IsClosed (S_other r))
    (hS_disj : ∀ r, Disjoint (Set.range G.core) (S_other r))
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M K)
    (hfin : ∀ b : Fin m, {p : SphereS2 × SphereS2 | G.core p.1 = (T b).core p.2}.Finite)
    (htr : ∀ (b : Fin m) (x y : SphereS2), G.core x = (T b).core y →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G x)
        (annularSphereLocalCoreMap4D (T b) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) :
    ∃ (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
      (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1),
      let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
      let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ
      Set.range gPos.framing ⊆ Set.range G.framing ∧
      Set.range gNeg.framing ⊆ Set.range G.framing ∧
      Function.Injective gPos.framing ∧
      Function.Injective gNeg.framing ∧
      (∀ (x : SphereS2) (u : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (gPos.framing (x, u)) ∘ annularSphereLocalFramedMap4D gPos x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, u.1)))) ∧
      (∀ (x : SphereS2) (u : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (gNeg.framing (x, u)) ∘ annularSphereLocalFramedMap4D gNeg x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, u.1)))) ∧
      Disjoint (Set.range gPos.framing) (Set.range gNeg.framing) ∧
      Disjoint (Set.range gPos.framing) (Set.range G.core) ∧
      Disjoint (Set.range gNeg.framing) (Set.range G.core) ∧
      (∀ r : Fin k, Disjoint (Set.range gPos.core) (S_other r)) ∧
      (∀ r : Fin k, Disjoint (Set.range gNeg.core) (S_other r)) ∧
      ∀ b : Fin m,
        ∃ (hfinP : {p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2}.Finite)
          (hfinN : {p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2}.Finite),
          (∀ p : SphereS2 × SphereS2, gPos.core p.1 = (T b).core p.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos p.1)
              (annularSphereLocalCoreMap4D (T b) p.2)
              (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0) ∧
          (∀ p : SphereS2 × SphereS2, gNeg.core p.1 = (T b).core p.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg p.1)
              (annularSphereLocalCoreMap4D (T b) p.2)
              (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0) ∧
          (letI : Fintype {p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2} := hfinP.fintype
           letI : Fintype {p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2} := hfinN.fintype
           (∑ p : {p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos p.1.1)
                (annularSphereLocalCoreMap4D (T b) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) +
            (∑ q : {p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg q.1.1)
                (annularSphereLocalCoreMap4D (T b) q.1.2)
                (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  -- Step 1: Uniform radius `ρ_S > 0` keeping `G.framing (·, v)` disjoint from every closed `S_other r`!
  have hρS_ex : ∀ r : Fin k, ∃ ρ > 0, ∀ (x : SphereS2) (v : ClosedD2), ‖v.1‖ < ρ → G.framing (x, v) ∉ S_other r := fun r => by
    have hO : IsOpen (G.framing ⁻¹' (S_other r)ᶜ) := (hS_closed r).isOpen_compl.preimage G.framing.continuous
    have h0 : ∀ x : SphereS2, (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ G.framing ⁻¹' (S_other r)ᶜ := fun x =>
      Set.disjoint_left.mp (hS_disj r) ⟨x, rfl⟩
    have hpt : ∀ x : SphereS2, ∃ ε > 0, Metric.ball x ε ×ˢ {v : ClosedD2 | ‖v.1‖ < ε} ⊆ G.framing ⁻¹' (S_other r)ᶜ := fun x => by
      rcases Metric.isOpen_iff.mp hO (x, ⟨0, mem_closedBall_self zero_le_one⟩) (h0 x) with ⟨ε, hε, hsub⟩
      refine ⟨ε, hε, fun q ⟨hq1, hq2⟩ => hsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hq1, by simpa [Subtype.dist_eq, dist_eq_norm] using hq2⟩
    choose rad hrad_pos hrad_sub using hpt
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun x => Metric.ball x (rad x))
      (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hrad_pos x)⟩)
    by_cases hs : s.Nonempty
    · refine ⟨s.inf' hs rad, (Finset.lt_inf'_iff hs).mpr fun c _ => hrad_pos c, fun x v hv => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov (mem_univ x)) with ⟨c, hcs, hxc⟩
      exact hrad_sub c ⟨hxc, lt_of_lt_of_le hv (Finset.inf'_le rad hcs)⟩
    · exact ⟨1, one_pos, fun x _ _ => by
        rcases mem_iUnion₂.mp (hs_cov (mem_univ x)) with ⟨c, hcs, _⟩
        exact False.elim (hs ⟨c, hcs⟩)⟩
  choose ρS hρS_pos hρS_spec using hρS_ex
  -- Step 2: Per-target persistence radius `ρ_T b > 0` for each `T b`!
  have hρT_ex : ∀ b : Fin m, ∃ ρ > 0,
      ∀ (v : Euc 2) (_hv : ‖v‖ < ρ) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let gV := G.shiftFrame v r hr hb
        ∃ (hfinV : {p : SphereS2 × SphereS2 | gV.core p.1 = (T b).core p.2}.Finite),
          (∀ p : SphereS2 × SphereS2, gV.core p.1 = (T b).core p.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gV p.1)
              (annularSphereLocalCoreMap4D (T b) p.2)
              (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0) ∧
          (letI : Fintype {p : SphereS2 × SphereS2 | gV.core p.1 = (T b).core p.2} := hfinV.fintype
           letI : Fintype {p : SphereS2 × SphereS2 | G.core p.1 = (T b).core p.2} := (hfin b).fintype
           (∑ p : {p : SphereS2 × SphereS2 | gV.core p.1 = (T b).core p.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gV p.1.1)
                (annularSphereLocalCoreMap4D (T b) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) =
           (∑ p : {p : SphereS2 × SphereS2 | G.core p.1 = (T b).core p.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G p.1.1)
                (annularSphereLocalCoreMap4D (T b) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) := by
    intro b
    let S_pts : Finset (SphereS2 × SphereS2) := (hfin b).toFinset
    -- Positive pairwise separation `d_sep > 0` between distinct points of `S_pts`:
    let pairs_ne : Finset ((SphereS2 × SphereS2) × (SphereS2 × SphereS2)) :=
      (S_pts ×ˢ S_pts).filter fun p => p.1 ≠ p.2
    let d_sep : ℝ := if h : pairs_ne.Nonempty then pairs_ne.inf' h (fun p => dist p.1 p.2) else 1
    have hd_sep_pos : 0 < d_sep := by
      dsimp only [d_sep]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun p hp => dist_pos.mpr (Finset.mem_filter.mp hp).2
      · exact one_pos
    have hd_sep_le : ∀ q₁ ∈ S_pts, ∀ q₂ ∈ S_pts, q₁ ≠ q₂ → d_sep ≤ dist q₁ q₂ := fun q₁ hq₁ q₂ hq₂ hne => by
      have hmem : (q₁, q₂) ∈ pairs_ne := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁, hq₂⟩, hne⟩
      have hne_p : pairs_ne.Nonempty := ⟨(q₁, q₂), hmem⟩
      dsimp only [d_sep]; rw [dite_eq_left hne_p]
      exact Finset.inf'_le (fun p : (SphereS2 × SphereS2) × (SphereS2 × SphereS2) => dist p.1 p.2) hmem
    -- For each coincidence `q = (x₀, y₀) ∈ S_pts`, get disjoint local persistence box `W_x q × W_y q`!
    have hloc : ∀ q : SphereS2 × SphereS2, ∃ (W_x W_y : Set SphereS2) (r_q : ℝ),
        IsOpen W_x ∧ q.1 ∈ W_x ∧ W_x ⊆ Metric.ball q.1 (d_sep / 2) ∧
        IsOpen W_y ∧ q.2 ∈ W_y ∧ W_y ⊆ Metric.ball q.2 (d_sep / 2) ∧ 0 < r_q ∧
        (q ∈ S_pts →
          ∀ (v : Euc 2) (_hv : ‖v‖ < r_q) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
            (∃! p : SphereS2 × SphereS2, p.1 ∈ W_x ∧ p.2 ∈ W_y ∧ (G.shiftFrame v r hr hb).core p.1 = (T b).core p.2) ∧
            (∀ p : SphereS2 × SphereS2, p.1 ∈ W_x → p.2 ∈ W_y → (G.shiftFrame v r hr hb).core p.1 = (T b).core p.2 →
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) p.1)
                  (annularSphereLocalCoreMap4D (T b) p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) =
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G q.1)
                  (annularSphereLocalCoreMap4D (T b) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2))) := fun q => by
      by_cases hq : q ∈ S_pts
      · have hq_eq : G.core q.1 = (T b).core q.2 := (hfin b).mem_toFinset.mp hq
        have hq_tr := htr b q.1 q.2 hq_eq
        have hswap : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.2)
            (annularSphereLocalCoreMap4D G q.1) (sphereLocalCoord4D q.2) (sphereLocalCoord4D q.1) =
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G q.1)
              (annularSphereLocalCoreMap4D (T b) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) :=
          manifoldTransverseSign4D_swap_a5d orient (by
            rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq_eq)
        obtain ⟨hHo, hq2_Ho, hHinv_c, hHinv_q2, hHinv_l, hHinv_r⟩ := hemisphereOpen_a5d_props q.2
        have hparam_cd : ContDiff ℝ ∞ (sphereLocalParam4D q.2) := by
          unfold sphereLocalParam4D; split_ifs
          · exact contDiff_sphereS2HemispherePlus
          · exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2_a5d.contDiff
        let pS2 : Euc 2 → SphereS2 := fun u => ⟨sphereLocalParam4D q.2 u, sphereLocalParam4D_mem_sphere q.2 u⟩
        have hpS2_cont : Continuous pS2 :=
          Continuous.subtype_mk hparam_cd.continuous (fun u => sphereLocalParam4D_mem_sphere q.2 u)
        let U_loc : Set (Euc 2) := pS2 ⁻¹' (hemisphereOpen_a5d q.2 ∩ Metric.ball q.2 (d_sep / 2))
        have hUloc_o : IsOpen U_loc := (hHo.inter Metric.isOpen_ball).preimage hpS2_cont
        have ha₀_Uloc : sphereLocalCoord4D q.2 ∈ U_loc := by
          have hEq : pS2 (sphereLocalCoord4D q.2) = q.2 := Subtype.ext (sphereLocalParam4D_apply_coord q.2)
          change pS2 (sphereLocalCoord4D q.2) ∈ hemisphereOpen_a5d q.2 ∩ Metric.ball q.2 (d_sep / 2)
          rw [hEq]; exact ⟨hq2_Ho, Metric.mem_ball_self (half_pos hd_sep_pos)⟩
        obtain ⟨W_a, W_x, r_q, hWa_o, ha_m, hWa_sub, hWx_o, hx_m, hWx_sub, hr_q_pos, _, hspec⟩ :=
          exists_local_transverse_persistence_6d orient G hUloc_o
            (contMDiff_annularSphereLocalCoreMap4D (T b) q.2).contMDiffOn ha₀_Uloc
            Metric.isOpen_ball q.1 (Metric.mem_ball_self (half_pos hd_sep_pos))
            (by rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq_eq.symm)
            (by rw [hswap]; exact hq_tr)
        let W_y : Set SphereS2 := hemisphereOpen_a5d q.2 ∩ hemisphereInv_a5d q.2 ⁻¹' W_a
        have hWy_o : IsOpen W_y := hHinv_c.isOpen_inter_preimage hHo hWa_o
        have hq2_Wy : q.2 ∈ W_y := ⟨hq2_Ho, by show hemisphereInv_a5d q.2 q.2 ∈ W_a; rwa [hHinv_q2]⟩
        have hWy_sub : W_y ⊆ Metric.ball q.2 (d_sep / 2) := fun y hy => by
          have hmem := (hWa_sub hy.2).2
          have hEq : pS2 (hemisphereInv_a5d q.2 y) = y := Subtype.ext (hHinv_l y hy.1)
          rwa [hEq] at hmem
        refine ⟨W_x, W_y, r_q, hWx_o, hx_m, hWx_sub, hWy_o, hq2_Wy, hWy_sub, hr_q_pos, fun _ v hv r hr hb => ?_⟩
        obtain ⟨⟨⟨a_s, x_s⟩, ⟨ha_s, hx_s, hhit_s⟩, huniq_s⟩, hsgn_s⟩ := hspec v hv r hr hb
        have hcore_T : ∀ y ∈ W_y, annularSphereLocalCoreMap4D (T b) q.2 (hemisphereInv_a5d q.2 y) = (T b).core y := fun y hy => by
          change (T b).extMap (sphereLocalParam4D q.2 (hemisphereInv_a5d q.2 y), 0) = (T b).core y
          rw [hHinv_l y hy.1]; exact (T b).extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
        constructor
        · let y_s : SphereS2 := pS2 a_s
          have hy_s_Wy : y_s ∈ W_y := ⟨(hWa_sub ha_s).1, by
            show hemisphereInv_a5d q.2 y_s ∈ W_a; rwa [hHinv_r a_s (hWa_sub ha_s).1]⟩
          have hys_hit : (G.shiftFrame v r hr hb).core x_s = (T b).core y_s := by
            rw [← hcore_T y_s hy_s_Wy, hHinv_r a_s (hWa_sub ha_s).1]; exact hhit_s.symm
          refine ⟨(x_s, y_s), ⟨hx_s, hy_s_Wy, hys_hit⟩, ?_⟩
          rintro ⟨x, y⟩ ⟨hx_W, hy_W, hxy⟩
          have heq_ax := huniq_s (hemisphereInv_a5d q.2 y, x) ⟨hy_W.2, hx_W, (hcore_T y hy_W).trans hxy.symm⟩
          have ha_eq : hemisphereInv_a5d q.2 y = a_s := congrArg Prod.fst heq_ax
          have hx_eq : x = x_s := congrArg Prod.snd heq_ax
          exact Prod.ext hx_eq (Subtype.ext (by rw [← hHinv_l y hy_W.1, ha_eq]))
        · rintro ⟨x, y⟩ hx_W hy_W hxy
          have h1 := hsgn_s (hemisphereInv_a5d q.2 y, x) hy_W.2 hx_W ((hcore_T y hy_W).trans hxy.symm)
          rw [hswap] at h1
          have hswap2 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.2)
              (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) x)
              (hemisphereInv_a5d q.2 y) (sphereLocalCoord4D x) =
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) x)
                (annularSphereLocalCoreMap4D (T b) q.2)
                (sphereLocalCoord4D x) (hemisphereInv_a5d q.2 y) :=
            manifoldTransverseSign4D_swap_a5d orient (by
              rw [hcore_T y hy_W, annularSphereLocalCoreMap4D_apply_coord]; exact hxy)
          rw [hswap2, manifoldTransverseSign4D_annular_invariant_right orient (T b) (hHinv_l y hy_W.1)] at h1
          exact h1
      · exact ⟨Metric.ball q.1 (d_sep / 2), Metric.ball q.2 (d_sep / 2), 1,
          Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd_sep_pos), Subset.rfl,
          Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd_sep_pos), Subset.rfl, one_pos,
          fun h => False.elim (hq h)⟩
    choose Wx Wy rq hWx_o hWx_m hWx_sub hWy_o hWy_m hWy_sub hrq_pos hrq_spec using hloc
    -- Compactness outside `⋃ q ∈ S_pts, Wx q ×ˢ Wy q`:
    let C_out : Set (SphereS2 × SphereS2) := (⋃ q ∈ S_pts, Wx q ×ˢ Wy q)ᶜ
    have hCout_cl : IsClosed C_out := (isOpen_biUnion fun q _ => (hWx_o q).prod (hWy_o q)).isClosed_compl
    have hCout_cpt : IsCompact C_out := hCout_cl.isCompact
    have hρ_out_ex : ∃ ρ_out > 0, ∀ (v : Euc 2), ‖v‖ < ρ_out → ∀ p ∈ C_out,
        ∀ (hv1 : ‖v‖ ≤ 1), G.framing (p.1, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩) ≠ (T b).core p.2 := by
      by_cases hne : C_out.Nonempty
      · have hdist_cont : Continuous (fun p : SphereS2 × SphereS2 => dist (G.core p.1) ((T b).core p.2)) :=
          (G.core.continuous.comp continuous_fst).dist ((T b).core.continuous.comp continuous_snd)
        obtain ⟨p_min, hp_min, hp_le⟩ := hCout_cpt.exists_isMinOn hne hdist_cont.continuousOn
        have hη_pos : 0 < dist (G.core p_min.1) ((T b).core p_min.2) := by
          refine dist_pos.mpr fun hEq => ?_
          have hmemS : p_min ∈ S_pts := (hfin b).mem_toFinset.mpr hEq
          exact hp_min (mem_iUnion₂.mpr ⟨p_min, hmemS, hWx_m p_min, hWy_m p_min⟩)
        set η := dist (G.core p_min.1) ((T b).core p_min.2)
        have : CompactSpace (SphereS2 × ClosedD2) := by
          have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
          infer_instance
        have huc := CompactSpace.uniformContinuous_of_continuous G.framing.continuous
        rcases Metric.uniformContinuous_iff.mp huc η hη_pos with ⟨δ, hδ_pos, hδ_spec⟩
        refine ⟨min δ 1, lt_min hδ_pos one_pos, fun v hv p hp hv1 hEq => ?_⟩
        have hclose : dist (G.framing (p.1, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)) (G.core p.1) < η := by
          apply hδ_spec
          rw [Prod.dist_eq, dist_self, max_lt_iff]
          exact ⟨hδ_pos, by simpa [Subtype.dist_eq, dist_eq_norm] using lt_of_lt_of_le hv (min_le_left _ _)⟩
        rw [hEq, dist_comm] at hclose
        have hge : η ≤ dist (G.core p.1) ((T b).core p.2) := hp_le hp
        linarith
      · refine ⟨1, one_pos, fun _ _ p hp _ => False.elim (hne ⟨p, hp⟩)⟩
    obtain ⟨ρ_out, hρout_pos, hρout_spec⟩ := hρ_out_ex
    let ρ_loc : ℝ := if h : S_pts.Nonempty then S_pts.inf' h rq else 1
    have hρloc_pos : 0 < ρ_loc := by
      dsimp only [ρ_loc]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun q _ => hrq_pos q
      · exact one_pos
    refine ⟨min ρ_out (min ρ_loc 1), lt_min hρout_pos (lt_min hρloc_pos one_pos), fun v hv r hr hb => ?_⟩
    let gV := G.shiftFrame v r hr hb
    have hv_out : ‖v‖ < ρ_out := lt_of_lt_of_le hv (min_le_left _ _)
    have hv_loc : ‖v‖ < ρ_loc := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
    have hv_le1 : ‖v‖ ≤ 1 := by linarith
    have hdisj_boxes : ∀ q₁ ∈ S_pts, ∀ q₂ ∈ S_pts, q₁ ≠ q₂ →
        Disjoint (Wx q₁ ×ˢ Wy q₁) (Wx q₂ ×ˢ Wy q₂) := fun q₁ hq₁ q₂ hq₂ hne => by
      rw [Set.disjoint_left]; rintro p ⟨hp1x, hp1y⟩ ⟨hp2x, hp2y⟩
      have h1 : dist p q₁ < d_sep / 2 := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp (hWx_sub q₁ hp1x), Metric.mem_ball.mp (hWy_sub q₁ hp1y)⟩
      have h2 : dist p q₂ < d_sep / 2 := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp (hWx_sub q₂ hp2x), Metric.mem_ball.mp (hWy_sub q₂ hp2y)⟩
      have htr := dist_triangle q₁ p q₂
      rw [dist_comm q₁ p] at htr
      linarith [hd_sep_le q₁ hq₁ q₂ hq₂ hne]
    -- Every coincidence `p` of `gV` with `T b` lies in a UNIQUE box `Wx q ×ˢ Wy q` (`q ∈ S_pts`)!
    have hcover_hit : ∀ p : SphereS2 × SphereS2, gV.core p.1 = (T b).core p.2 →
        ∃ q ∈ S_pts, p ∈ Wx q ×ˢ Wy q := fun p hp => by
      by_contra hnot
      have hpC : p ∈ C_out := by
        intro hm; rcases mem_iUnion₂.mp hm with ⟨q, hq, hpq⟩; exact hnot ⟨q, hq, hpq⟩
      have hcore_eq : gV.core p.1 = G.framing (p.1, ⟨v, mem_closedBall_zero_iff.mpr hv_le1⟩) := by
        change G.framing (p.1, ⟨v + r • 0, _⟩) = _; congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
      exact hρout_spec v hv_out p hpC hv_le1 (hcore_eq.symm.trans hp)
    have hq_ex : ∀ q : {p : SphereS2 × SphereS2 | G.core p.1 = (T b).core p.2},
        ∃! p : SphereS2 × SphereS2, p.1 ∈ Wx q.1 ∧ p.2 ∈ Wy q.1 ∧ gV.core p.1 = (T b).core p.2 := fun q => by
      have hqS : q.1 ∈ S_pts := (hfin b).mem_toFinset.mpr q.2
      have hvq : ‖v‖ < rq q.1 := by
        have hle : ρ_loc ≤ rq q.1 := by
          dsimp only [ρ_loc]; rw [dite_eq_left ⟨q.1, hqS⟩]; exact Finset.inf'_le rq hqS
        linarith
      exact (hrq_spec q.1 hqS v hvq r hr hb).1
    choose toP htoP_mem htoP_uniq using hq_ex
    let eBij : ↥{p : SphereS2 × SphereS2 | G.core p.1 = (T b).core p.2} ≃
        ↥{p : SphereS2 × SphereS2 | gV.core p.1 = (T b).core p.2} :=
      { toFun := fun q => ⟨toP q, (htoP_mem q).2.2⟩
        invFun := fun p =>
          let q := Classical.choose (hcover_hit p.1 p.2)
          ⟨q, (hfin b).mem_toFinset.mp (Classical.choose_spec (hcover_hit p.1 p.2)).1⟩
        left_inv := fun q => by
          set q' := Classical.choose (hcover_hit (toP q) (htoP_mem q).2.2)
          have hq'S : q' ∈ S_pts := (Classical.choose_spec (hcover_hit (toP q) (htoP_mem q).2.2)).1
          have hq'mem : toP q ∈ Wx q' ×ˢ Wy q' := (Classical.choose_spec (hcover_hit (toP q) (htoP_mem q).2.2)).2
          apply Subtype.ext
          by_contra hne
          exact Set.disjoint_left.mp (hdisj_boxes q' hq'S q.1 ((hfin b).mem_toFinset.mpr q.2) hne)
            hq'mem ⟨(htoP_mem q).1, (htoP_mem q).2.1⟩
        right_inv := fun p => by
          set q := Classical.choose (hcover_hit p.1 p.2)
          have hqS : q ∈ S_pts := (Classical.choose_spec (hcover_hit p.1 p.2)).1
          have hqmem : p.1 ∈ Wx q ×ˢ Wy q := (Classical.choose_spec (hcover_hit p.1 p.2)).2
          apply Subtype.ext
          exact (htoP_uniq ⟨q, (hfin b).mem_toFinset.mp hqS⟩ p.1 ⟨hqmem.1, hqmem.2, p.2⟩).symm }
    have : Finite ↥{p : SphereS2 × SphereS2 | G.core p.1 = (T b).core p.2} := (hfin b).to_subtype
    have hfinV : {p : SphereS2 × SphereS2 | gV.core p.1 = (T b).core p.2}.Finite :=
      Set.finite_coe_iff.mp (Finite.of_equiv _ eBij)
    have hsgn_eq : ∀ q : ↥{p : SphereS2 × SphereS2 | G.core p.1 = (T b).core p.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gV (eBij q).1.1)
            (annularSphereLocalCoreMap4D (T b) (eBij q).1.2)
            (sphereLocalCoord4D (eBij q).1.1) (sphereLocalCoord4D (eBij q).1.2) =
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G q.1.1)
            (annularSphereLocalCoreMap4D (T b) q.1.2)
            (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) := fun q => by
      have hqS : q.1 ∈ S_pts := (hfin b).mem_toFinset.mpr q.2
      have hvq : ‖v‖ < rq q.1 := by
        have hle : ρ_loc ≤ rq q.1 := by dsimp only [ρ_loc]; rw [dite_eq_left ⟨q.1, hqS⟩]; exact Finset.inf'_le rq hqS
        linarith
      exact (hrq_spec q.1 hqS v hvq r hr hb).2 (toP q) (htoP_mem q).1 (htoP_mem q).2.1 (htoP_mem q).2.2
    refine ⟨hfinV, fun p hp => ?_, ?_⟩
    · let q := eBij.symm ⟨p, hp⟩
      have hpeq : (eBij q).1 = p := congrArg Subtype.val (eBij.apply_symm_apply ⟨p, hp⟩)
      rw [← hpeq, hsgn_eq q]; exact htr b q.1.1 q.1.2 q.2
    · let : Fintype ↥{p : SphereS2 × SphereS2 | gV.core p.1 = (T b).core p.2} := hfinV.fintype
      let : Fintype ↥{p : SphereS2 × SphereS2 | G.core p.1 = (T b).core p.2} := (hfin b).fintype
      rw [← Equiv.sum_comp eBij]
      exact Finset.sum_congr rfl fun q _ => hsgn_eq q
  choose ρT hρT_pos hρT_spec using hρT_ex
  -- Step 3: Pick single `ρ > 0` below all `ρS r`, `ρT b`, and `1`, then choose `v₁, v₂, r₀`!
  let ρ_allS : ℝ := if h : (Finset.univ : Finset (Fin k)).Nonempty then Finset.univ.inf' h ρS else 1
  let ρ_allT : ℝ := if h : (Finset.univ : Finset (Fin m)).Nonempty then Finset.univ.inf' h ρT else 1
  have hρallS_pos : 0 < ρ_allS := by
    dsimp only [ρ_allS]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun r _ => hρS_pos r
    · exact one_pos
  have hρallT_pos : 0 < ρ_allT := by
    dsimp only [ρ_allT]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun b _ => hρT_pos b
    · exact one_pos
  let ρ₁ : ℝ := min 1 (min ρ_allS ρ_allT)
  have hρ₁_pos : 0 < ρ₁ := lt_min one_pos (lt_min hρallS_pos hρallT_pos)
  have hρ₁_le1 : ρ₁ ≤ 1 := min_le_left _ _
  let v₁ : Euc 2 := WithLp.toLp 2 ![ρ₁ / 4, 0]
  let v₂ : Euc 2 := WithLp.toLp 2 ![3 * ρ₁ / 4, 0]
  let r₀ : ℝ := ρ₁ / 8
  have hr₀_pos : 0 < r₀ := by positivity
  have hv₁_norm : ‖v₁‖ = ρ₁ / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v₁, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact Real.sqrt_sq (by positivity)
  have hv₂_norm : ‖v₂‖ = 3 * ρ₁ / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v₂, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact Real.sqrt_sq (by positivity)
  have hb₁ : ‖v₁‖ + r₀ ≤ 1 := by rw [hv₁_norm]; dsimp only [r₀]; linarith
  have hb₂ : ‖v₂‖ + r₀ ≤ 1 := by rw [hv₂_norm]; dsimp only [r₀]; linarith
  have hv12_norm : ‖v₁ - v₂‖ = ρ₁ / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (v₁ - v₂) 0 = -(ρ₁ / 2) := by change ρ₁ / 4 - 3 * ρ₁ / 4 = -(ρ₁ / 2); ring
    have h1 : (v₁ - v₂) 1 = 0 := by change (0 : ℝ) - 0 = 0; ring
    simp only [h0, h1, Real.norm_eq_abs, sq_abs, neg_sq, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact Real.sqrt_sq (by positivity)
  let gPos := G.shiftFrame v₁ r₀ hr₀_pos hb₁
  let g2 := G.shiftFrame v₂ r₀ hr₀_pos hb₂
  let gNeg := g2.reverseOrientZ
  have hdisj_g0 : ∀ (v : Euc 2) (hb : ‖v‖ + r₀ ≤ 1), r₀ < ‖v‖ →
      Disjoint (Set.range (G.shiftFrame v r₀ hr₀_pos hb).framing) (Set.range G.core) := fun v hb hgt => by
    rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨x, hEq⟩
    have h1 := hG_inj hEq.symm
    have h2 : v + r₀ • a.2.1 = 0 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) h1
    have hv_eq : v = -(r₀ • a.2.1) := eq_neg_of_add_eq_zero_left h2
    have hle : ‖v‖ ≤ r₀ := by
      rw [hv_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      have := mem_closedBall_zero_iff.mp a.2.2; nlinarith
    linarith
  refine ⟨v₁, v₂, r₀, hr₀_pos, hb₁, hb₂,
    G.shiftFrame_range_subset v₁ r₀ hr₀_pos hb₁,
    (g2.reverseOrientZ_range_framing).trans_subset (G.shiftFrame_range_subset v₂ r₀ hr₀_pos hb₂),
    G.shiftFrame_framing_inj hG_inj v₁ r₀ hr₀_pos hb₁,
    g2.reverseOrientZ_framing_inj (G.shiftFrame_framing_inj hG_inj v₂ r₀ hr₀_pos hb₂),
    fun x u => G.shiftFrame_bijective_fderiv hG_bij v₁ r₀ hr₀_pos hb₁ x u,
    fun x u => g2.reverseOrientZ_bijective_fderiv (fun x' u' => G.shiftFrame_bijective_fderiv hG_bij v₂ r₀ hr₀_pos hb₂ x' u') x u,
    by rw [g2.reverseOrientZ_range_framing]; exact G.shiftFrame_disjoint_of_sep hG_inj hr₀_pos hr₀_pos hb₁ hb₂ (by rw [hv12_norm]; dsimp only [r₀]; linarith),
    hdisj_g0 v₁ hb₁ (by rw [hv₁_norm]; dsimp only [r₀]; linarith),
    by rw [g2.reverseOrientZ_range_framing]; exact hdisj_g0 v₂ hb₂ (by rw [hv₂_norm]; dsimp only [r₀]; linarith),
    fun r => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hS
      have hle : ρ₁ ≤ ρS r := ((min_le_right _ _).trans (min_le_left _ _)).trans (by
        dsimp only [ρ_allS]; rw [dite_eq_left ⟨r, Finset.mem_univ r⟩]; exact Finset.inf'_le ρS (Finset.mem_univ r))
      have h1 : gPos.core x = G.framing (x, ⟨v₁, mem_closedBall_zero_iff.mpr (by linarith)⟩) := by
        change G.framing (x, ⟨v₁ + r₀ • 0, _⟩) = _; congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
      rw [h1] at hS
      exact hρS_spec r x ⟨v₁, mem_closedBall_zero_iff.mpr (by linarith)⟩ (by rw [hv₁_norm]; linarith) hS,
    fun r => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hS
      have hle : ρ₁ ≤ ρS r := ((min_le_right _ _).trans (min_le_left _ _)).trans (by
        dsimp only [ρ_allS]; rw [dite_eq_left ⟨r, Finset.mem_univ r⟩]; exact Finset.inf'_le ρS (Finset.mem_univ r))
      have h1 : gNeg.core x = G.framing (reflectZSphereS2 x, ⟨v₂, mem_closedBall_zero_iff.mpr (by linarith)⟩) := by
        change G.framing (reflectZSphereS2 x, ⟨v₂ + r₀ • 0, _⟩) = _; congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
      rw [h1] at hS
      exact hρS_spec r (reflectZSphereS2 x) ⟨v₂, mem_closedBall_zero_iff.mpr (by linarith)⟩ (by rw [hv₂_norm]; linarith) hS,
    fun b => ?_⟩
  have hρb_le : ρ₁ ≤ ρT b := ((min_le_right _ _).trans (min_le_right _ _)).trans (by
    dsimp only [ρ_allT]; rw [dite_eq_left ⟨b, Finset.mem_univ b⟩]; exact Finset.inf'_le ρT (Finset.mem_univ b))
  obtain ⟨hfinP, htrP, hsumP⟩ := hρT_spec b v₁ (by rw [hv₁_norm]; linarith) r₀ hr₀_pos hb₁
  obtain ⟨hfin2, htr2, hsum2⟩ := hρT_spec b v₂ (by rw [hv₂_norm]; linarith) r₀ hr₀_pos hb₂
  -- Bijection between `gNeg ∩ T b` and `g2 ∩ T b` via `reflectZSphereS2` flipping EVERY sign!
  let eNeg : ↥{p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2} ≃
      ↥{p : SphereS2 × SphereS2 | g2.core p.1 = (T b).core p.2} :=
    { toFun := fun p => ⟨(reflectZSphereS2 p.1.1, p.1.2), p.2⟩
      invFun := fun p => ⟨(reflectZSphereS2 p.1.1, p.1.2), by
        change g2.core (reflectZSphereS2 (reflectZSphereS2 p.1.1)) = (T b).core p.1.2
        rw [reflectZSphereS2_invol]; exact p.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (reflectZSphereS2_invol _) rfl)
      right_inv := fun p => Subtype.ext (Prod.ext (reflectZSphereS2_invol _) rfl) }
  have : Finite ↥{p : SphereS2 × SphereS2 | g2.core p.1 = (T b).core p.2} := hfin2.to_subtype
  have hfinN : {p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eNeg.symm)
  have hflip : ∀ p : SphereS2 × SphereS2, gNeg.core p.1 = (T b).core p.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg p.1)
          (annularSphereLocalCoreMap4D (T b) p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) =
        - manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g2 (reflectZSphereS2 p.1))
            (annularSphereLocalCoreMap4D (T b) p.2)
            (sphereLocalCoord4D (reflectZSphereS2 p.1)) (sphereLocalCoord4D p.2) := fun p hp => by
    have hsw1 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg p.1)
        (annularSphereLocalCoreMap4D (T b) p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) =
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.2)
          (annularSphereLocalCoreMap4D gNeg p.1) (sphereLocalCoord4D p.2) (sphereLocalCoord4D p.1) :=
      manifoldTransverseSign4D_swap_a5d orient (by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hp.symm)
    have hsw2 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.2)
        (annularSphereLocalCoreMap4D g2 (reflectZSphereS2 p.1))
        (sphereLocalCoord4D p.2) (sphereLocalCoord4D (reflectZSphereS2 p.1)) =
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g2 (reflectZSphereS2 p.1))
          (annularSphereLocalCoreMap4D (T b) p.2)
          (sphereLocalCoord4D (reflectZSphereS2 p.1)) (sphereLocalCoord4D p.2) :=
      manifoldTransverseSign4D_swap_a5d orient (by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hp)
    rw [hsw1, manifoldTransverseSign4D_annular_reverseOrientZ_right orient g2 p.1
      (by rw [annularSphereLocalCoreMap4D_apply_coord]; exact hp.symm), hsw2]
  refine ⟨hfinP, hfinN, htrP, fun p hp => ?_, ?_⟩
  · rw [hflip p hp, neg_ne_zero]; exact htr2 (reflectZSphereS2 p.1, p.2) hp
  · let : Fintype ↥{p : SphereS2 × SphereS2 | gPos.core p.1 = (T b).core p.2} := hfinP.fintype
    let : Fintype ↥{p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2} := hfinN.fintype
    let : Fintype ↥{p : SphereS2 × SphereS2 | g2.core p.1 = (T b).core p.2} := hfin2.fintype
    have hsumN : (∑ q : ↥{p : SphereS2 × SphereS2 | gNeg.core p.1 = (T b).core p.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg q.1.1)
          (annularSphereLocalCoreMap4D (T b) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
      - (∑ q : ↥{p : SphereS2 × SphereS2 | g2.core p.1 = (T b).core p.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g2 q.1.1)
          (annularSphereLocalCoreMap4D (T b) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) := by
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp eNeg]
      exact Finset.sum_congr rfl fun q _ => hflip q.1 q.2
    rw [hsumP, hsumN, hsum2, add_neg_cancel]

end Part3AAnnularPushoffs

/-! ## Part 3B — Symmetric 3-Zone Double-Tubed Annular Framed Necks (`DoubleTubedAnnularNeckData`) -/

section Part3BDoubleTubedAnnularNecks

/-- Radial normalization `x ↦ ‖x‖⁻¹ • x` on `Euc 3`: smooth on `{x ≠ 0}`, lands in `SphereS2`,
and restricts to the identity on `SphereS2`. -/
def unitVec3 (x : Euc 3) : Euc 3 := ‖x‖⁻¹ • x

lemma unitVec3_norm {x : Euc 3} (hx : x ≠ 0) : ‖unitVec3 x‖ = 1 := by
  unfold unitVec3
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hx),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma unitVec3_mem_sphere {x : Euc 3} (hx : x ≠ 0) : unitVec3 x ∈ SphereS2 :=
  mem_sphere_zero_iff_norm.mpr (unitVec3_norm hx)

lemma unitVec3_of_mem_sphere {x : Euc 3} (hx : x ∈ SphereS2) : unitVec3 x = x := by
  unfold unitVec3
  rw [mem_sphere_zero_iff_norm.mp hx, inv_one, one_smul]

lemma unitVec3_ne_zero {x : Euc 3} (hx : x ≠ 0) : unitVec3 x ≠ 0 := by
  intro h0
  have h1 := unitVec3_norm hx
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

lemma contDiffAt_unitVec3 {x : Euc 3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ unitVec3 x :=
  ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

lemma unitVec3_sq_xy {x : Euc 3} (hx : x ≠ 0) :
    unitVec3 x 0 ^ 2 + unitVec3 x 1 ^ 2 = 1 - unitVec3 x 2 ^ 2 := by
  have h := congrArg (fun t : ℝ => t ^ 2) (unitVec3_norm hx)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  linarith

lemma unitVec3_reflectZ (x : Euc 3) : unitVec3 (reflectZEuc3CLE x) = reflectZEuc3CLE (unitVec3 x) := by
  have hn : ‖reflectZEuc3CLE x‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    congr 1; simp [reflectZEuc3CLE, Real.norm_eq_abs, sq_abs]
  unfold unitVec3
  rw [hn, map_smul]

/-- **Master Orientation-Preserving Radial Sphere Diffeomorphism Lemma (`sphereRadialDiffeo_stereo_props_a5d`)**:
For ANY radially symmetric sphere map `F (x, y, z) = (σ(z) x, σ(z) y, φ(z))` with `φ' > 0`, `σ > 0`,
and `σ(z)² (1 - z²) = 1 - φ(z)²` on `z ∈ Ioo a b` (and `z = 1` when `b = 1`), the stereographic
conjugate `τ(u) = ((1 + z) σ(z) / (1 + φ(z))) • u` (`z = (1 - ‖u‖²)/(1 + ‖u‖²)`) is `ContDiffAt ℝ ∞`,
satisfies `sphereS2HemispherePlus (τ u) = F (sphereS2HemispherePlus u)`, and has strictly positive
Jacobian determinant `0 < det Dτ(u)`! -/
private lemma sphereRadialDiffeo_stereo_props_a5d
    (φ σ : ℝ → ℝ) {a b : ℝ} (ha : -1 < a) (hb : b ≤ 1)
    (hφ_cd : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → ContDiffAt ℝ ∞ φ z)
    (hφ_deriv_pos : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → 0 < deriv φ z)
    (hφ_gt : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → -1 < φ z)
    (hσ_cd : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → ContDiffAt ℝ ∞ σ z)
    (hσ_pos : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → 0 < σ z)
    (hσ_sq : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → σ z ^ 2 * (1 - z ^ 2) = 1 - φ z ^ 2)
    (hφ_cd_hi : b = 1 → ContDiffAt ℝ ∞ φ 1)
    (hσ_cd_hi : b = 1 → ContDiffAt ℝ ∞ σ 1) :
    let F : Euc 3 → Euc 3 := fun w => WithLp.toLp 2 ![σ (w 2) * w 0, σ (w 2) * w 1, φ (w 2)]
    let zOf : ℝ → ℝ := fun t => (1 - t) / (1 + t)
    let g : ℝ → ℝ := fun t => (1 + zOf t) * σ (zOf t) / (1 + φ (zOf t))
    let τ : Euc 2 → Euc 2 := fun u => g (u 0 ^ 2 + u 1 ^ 2) • u
    ∀ u : Euc 2,
      let z := (sphereS2HemispherePlus u) 2
      a < z → (z < b ∨ (b = 1 ∧ z = 1)) →
        sphereS2HemispherePlus (τ u) = F (sphereS2HemispherePlus u) ∧
        ContDiffAt ℝ ∞ τ u ∧
        0 < LinearMap.det (fderiv ℝ τ u).toLinearMap := by
  intro F zOf g τ u z hza hzb
  have hu_t_nn : 0 ≤ u 0 ^ 2 + u 1 ^ 2 := by positivity
  set t : ℝ := u 0 ^ 2 + u 1 ^ 2
  have h1t : 0 < 1 + t := by linarith
  have hz_eq : z = zOf t := by
    change (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = (1 - t) / (1 + t)
    unfold stereoDenom; dsimp only [t]; congr 1 <;> ring
  have hz_cond : a < zOf t ∧ (zOf t < b ∨ (b = 1 ∧ zOf t = 1)) := hz_eq ▸ ⟨hza, hzb⟩
  have h1z : 1 + zOf t = 2 / (1 + t) := by dsimp only [zOf]; field_simp [h1t.ne']; ring
  have h1z_pos : 0 < 1 + zOf t := by rw [h1z]; positivity
  have h1z2 : 1 - zOf t ^ 2 = 4 * t / (1 + t) ^ 2 := by dsimp only [zOf]; field_simp [h1t.ne']; ring
  have h1φ_pos : 0 < 1 + φ (zOf t) := by linarith [hφ_gt (zOf t) hz_cond.1 hz_cond.2]
  have hσ_p : 0 < σ (zOf t) := hσ_pos (zOf t) hz_cond.1 hz_cond.2
  have hg_pos : 0 < g t := div_pos (mul_pos h1z_pos hσ_p) h1φ_pos
  have hsq_g : t * g t ^ 2 = (1 - φ (zOf t)) / (1 + φ (zOf t)) := by
    have hsq := hσ_sq (zOf t) hz_cond.1 hz_cond.2
    have hnum : t * (1 + zOf t) ^ 2 = 1 - zOf t ^ 2 := by rw [h1z, h1z2]; field_simp [h1t.ne']; ring
    have h1 : t * g t ^ 2 = (σ (zOf t) ^ 2 * (1 - zOf t ^ 2)) / (1 + φ (zOf t)) ^ 2 := by
      dsimp only [g]
      calc t * ((1 + zOf t) * σ (zOf t) / (1 + φ (zOf t))) ^ 2
          = (σ (zOf t) ^ 2 * (t * (1 + zOf t) ^ 2)) / (1 + φ (zOf t)) ^ 2 := by
            field_simp [h1φ_pos.ne']
        _ = (σ (zOf t) ^ 2 * (1 - zOf t ^ 2)) / (1 + φ (zOf t)) ^ 2 := by rw [hnum]
    rw [h1, hsq]
    have hfac : 1 - φ (zOf t) ^ 2 = (1 - φ (zOf t)) * (1 + φ (zOf t)) := by ring
    rw [hfac]; field_simp [h1φ_pos.ne']
  -- (1) Exact stereographic conjugation identity
  have hconj : sphereS2HemispherePlus (τ u) = F (sphereS2HemispherePlus u) := by
    have hτ0 : τ u 0 = g t * u 0 := rfl
    have hτ1 : τ u 1 = g t * u 1 := rfl
    have hden_τ : stereoDenom (τ u) = 2 / (1 + φ (zOf t)) := by
      unfold stereoDenom
      rw [hτ0, hτ1]
      have hsum : 1 + (g t * u 0) ^ 2 + (g t * u 1) ^ 2 = 1 + t * g t ^ 2 := by dsimp only [t]; ring
      rw [hsum, hsq_g]; field_simp [h1φ_pos.ne']; ring
    have hden_u : stereoDenom u = 1 + t := by unfold stereoDenom; dsimp only [t]; ring
    have hden_τ_ne : stereoDenom (τ u) ≠ 0 := by rw [hden_τ]; positivity
    refine PiLp.ext fun i => ?_
    match i with
    | 0 =>
      change 2 * τ u 0 / stereoDenom (τ u) = σ z * (2 * u 0 / stereoDenom u)
      rw [hτ0, hden_τ, hden_u, hz_eq]
      dsimp only [g]; rw [h1z]
      field_simp [h1φ_pos.ne', h1t.ne']
    | 1 =>
      change 2 * τ u 1 / stereoDenom (τ u) = σ z * (2 * u 1 / stereoDenom u)
      rw [hτ1, hden_τ, hden_u, hz_eq]
      dsimp only [g]; rw [h1z]
      field_simp [h1φ_pos.ne', h1t.ne']
    | 2 =>
      change (1 - τ u 0 ^ 2 - τ u 1 ^ 2) / stereoDenom (τ u) = φ z
      rw [hτ0, hτ1, hden_τ, hz_eq]
      have hsum : 1 - (g t * u 0) ^ 2 - (g t * u 1) ^ 2 = 1 - t * g t ^ 2 := by dsimp only [t]; ring
      rw [hsum, hsq_g]
      field_simp [h1φ_pos.ne']; ring
  -- (2) `ContDiffAt ℝ ∞ g t` and `ContDiffAt ℝ ∞ τ u`
  have hzOf_cd : ContDiffAt ℝ ∞ zOf t :=
    (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) h1t.ne'
  have hφ_at : ContDiffAt ℝ ∞ φ (zOf t) := by
    rcases hz_cond.2 with hlt | ⟨hb1, hz1⟩
    · exact hφ_cd (zOf t) hz_cond.1 (Or.inl hlt)
    · rw [hz1]; exact hφ_cd_hi hb1
  have hσ_at : ContDiffAt ℝ ∞ σ (zOf t) := by
    rcases hz_cond.2 with hlt | ⟨hb1, hz1⟩
    · exact hσ_cd (zOf t) hz_cond.1 (Or.inl hlt)
    · rw [hz1]; exact hσ_cd_hi hb1
  have hg_cd : ContDiffAt ℝ ∞ g t :=
    ((contDiffAt_const.add hzOf_cd).mul (hσ_at.comp t hzOf_cd)).div
      (contDiffAt_const.add (hφ_at.comp t hzOf_cd)) h1φ_pos.ne'
  have hnormsq_cd : ContDiff ℝ ∞ (fun v : Euc 2 => v 0 ^ 2 + v 1 ^ 2) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2)
  have hτ_cd : ContDiffAt ℝ ∞ τ u :=
    (hg_cd.comp u hnormsq_cd.contDiffAt).smul contDiffAt_id
  -- (3) Exact `det Dτ(u) = g(t)² + 2 * t * g(t) * g'(t) > 0`!
  have hdet_pos : 0 < LinearMap.det (fderiv ℝ τ u).toLinearMap := by
    have hg_d : HasDerivAt g (deriv g t) t := (hg_cd.differentiableAt (by simp)).hasDerivAt
    have hns_fd : HasFDerivAt (fun v : Euc 2 => v 0 ^ 2 + v 1 ^ 2)
        ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
         (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
      have h0 : HasFDerivAt (fun v : Euc 2 => v 0 ^ 2)
          ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u := by
        have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)
        convert (hasDerivAt_pow 2 (u 0)).comp_hasFDerivAt u hp using 1
        ext h; simp; ring
      have h1 : HasFDerivAt (fun v : Euc 2 => v 1 ^ 2)
          ((2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
        have hp := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := u)
        convert (hasDerivAt_pow 2 (u 1)).comp_hasFDerivAt u hp using 1
        ext h; simp; ring
      exact h0.add h1
    have hgo_fd : HasFDerivAt (fun v : Euc 2 => g (v 0 ^ 2 + v 1 ^ 2))
        (deriv g t • ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) u := by
      simpa only [Function.comp_def] using hg_d.comp_hasFDerivAt u hns_fd
    have hτ_fd : HasFDerivAt τ
        ((deriv g t • ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight u +
          g t • ContinuousLinearMap.id ℝ (Euc 2)) u :=
      (hgo_fd.smul (hasFDerivAt_id u)).congr_fderiv (add_comm _ _)
    rw [hτ_fd.fderiv]
    let L := (deriv g t • ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight u +
          g t • ContinuousLinearMap.id ℝ (Euc 2)
    let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B2, Matrix.det_fin_two]
    have hproj : ∀ (i : Fin 2) (v : Euc 2), EuclideanSpace.proj (𝕜 := ℝ) i v = v i := fun _ _ => rfl
    have h00 : LinearMap.toMatrix B2 B2 L.toLinearMap 0 0 = g t + 2 * deriv g t * u 0 ^ 2 := by
      simp only [LinearMap.toMatrix_apply, B2, L, ContinuousLinearMap.coe_coe,
        add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.basisFun_apply, hproj, PiLp.single_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
      norm_num; ring
    have h01 : LinearMap.toMatrix B2 B2 L.toLinearMap 0 1 = 2 * deriv g t * u 0 * u 1 := by
      simp only [LinearMap.toMatrix_apply, B2, L, ContinuousLinearMap.coe_coe,
        add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.basisFun_apply, hproj, PiLp.single_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
      norm_num; ring
    have h10 : LinearMap.toMatrix B2 B2 L.toLinearMap 1 0 = 2 * deriv g t * u 0 * u 1 := by
      simp only [LinearMap.toMatrix_apply, B2, L, ContinuousLinearMap.coe_coe,
        add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.basisFun_apply, hproj, PiLp.single_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte]
      ring
    have h11 : LinearMap.toMatrix B2 B2 L.toLinearMap 1 1 = g t + 2 * deriv g t * u 1 ^ 2 := by
      simp only [LinearMap.toMatrix_apply, B2, L, ContinuousLinearMap.coe_coe,
        add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.basisFun_apply, hproj, PiLp.single_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
      norm_num; ring
    rw [h00, h01, h10, h11]
    have hdet_eq : (g t + 2 * deriv g t * u 0 ^ 2) * (g t + 2 * deriv g t * u 1 ^ 2) -
        (2 * deriv g t * u 0 * u 1) * (2 * deriv g t * u 0 * u 1) =
        g t ^ 2 + 2 * t * g t * deriv g t := by dsimp only [t]; ring
    rw [hdet_eq]
    by_cases ht0 : t = 0
    · have hg0 : 0 < g 0 := ht0 ▸ hg_pos
      rw [ht0]; simp only [mul_zero, zero_mul, add_zero]; exact sq_pos_of_pos hg0
    · have ht_pos : 0 < t := lt_of_le_of_ne hu_t_nn (Ne.symm ht0)
      have hz_lt1 : zOf t < 1 := by
        dsimp only [zOf]; rw [div_lt_one h1t]; linarith
      have hz_ltb : zOf t < b := by
        rcases hz_cond.2 with hlt | ⟨hb1, hz1⟩
        · exact hlt
        · linarith
      have hopen : IsOpen {s : ℝ | 0 < s ∧ a < zOf s ∧ zOf s < b} := by
        have hc : ContinuousOn zOf {s : ℝ | 0 < s} :=
          (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
            (fun s hs => by have : 0 < s := hs; linarith)
        have h1 : IsOpen ({s : ℝ | 0 < s} ∩ zOf ⁻¹' Ioo a b) :=
          hc.isOpen_inter_preimage isOpen_Ioi isOpen_Ioo
        convert h1 using 1; ext s; simp
      have hev : (fun s => s * g s ^ 2) =ᶠ[𝓝 t] fun s => (1 - φ (zOf s)) / (1 + φ (zOf s)) := by
        filter_upwards [hopen.mem_nhds ⟨ht_pos, hz_cond.1, hz_ltb⟩] with s ⟨hs_pos, hsa, hsb⟩
        have h1s : 0 < 1 + s := by linarith
        have h1zs : 1 + zOf s = 2 / (1 + s) := by dsimp only [zOf]; field_simp [h1s.ne']; ring
        have h1zs2 : 1 - zOf s ^ 2 = 4 * s / (1 + s) ^ 2 := by dsimp only [zOf]; field_simp [h1s.ne']; ring
        have h1φs : 0 < 1 + φ (zOf s) := by linarith [hφ_gt (zOf s) hsa (Or.inl hsb)]
        have hsqs := hσ_sq (zOf s) hsa (Or.inl hsb)
        have hnum : s * (1 + zOf s) ^ 2 = 1 - zOf s ^ 2 := by rw [h1zs, h1zs2]; field_simp [h1s.ne']; ring
        have h1 : s * g s ^ 2 = (σ (zOf s) ^ 2 * (1 - zOf s ^ 2)) / (1 + φ (zOf s)) ^ 2 := by
          dsimp only [g]
          calc s * ((1 + zOf s) * σ (zOf s) / (1 + φ (zOf s))) ^ 2
              = (σ (zOf s) ^ 2 * (s * (1 + zOf s) ^ 2)) / (1 + φ (zOf s)) ^ 2 := by
                field_simp [h1φs.ne']
            _ = (σ (zOf s) ^ 2 * (1 - zOf s ^ 2)) / (1 + φ (zOf s)) ^ 2 := by rw [hnum]
        rw [h1, hsqs]
        have hfac : 1 - φ (zOf s) ^ 2 = (1 - φ (zOf s)) * (1 + φ (zOf s)) := by ring
        rw [hfac]; field_simp [h1φs.ne']
      have hd1 : HasDerivAt (fun s => s * g s ^ 2) (g t ^ 2 + 2 * t * g t * deriv g t) t := by
        have hsq_d : HasDerivAt (fun s => g s ^ 2) (2 * g t * deriv g t) t :=
          (hg_d.pow 2).congr_deriv (by push_cast; ring)
        exact ((hasDerivAt_id t).fun_mul hsq_d).congr_deriv (by dsimp only [id]; ring)
      have hzOf_d : HasDerivAt zOf (-2 / (1 + t) ^ 2) t := by
        have hq := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_div
          ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)) h1t.ne'
        exact hq.congr_deriv (by dsimp only [id]; field_simp [h1t.ne']; ring)
      have hφ_d : HasDerivAt φ (deriv φ (zOf t)) (zOf t) := (hφ_at.differentiableAt (by simp)).hasDerivAt
      have hφz_d : HasDerivAt (fun s => φ (zOf s)) (deriv φ (zOf t) * (-2 / (1 + t) ^ 2)) t :=
        hφ_d.comp t hzOf_d
      have hd2 : HasDerivAt (fun s => (1 - φ (zOf s)) / (1 + φ (zOf s)))
          (4 * deriv φ (zOf t) / ((1 + t) ^ 2 * (1 + φ (zOf t)) ^ 2)) t := by
        have hq := ((hasDerivAt_const t (1 : ℝ)).sub hφz_d).div
          ((hasDerivAt_const t (1 : ℝ)).add hφz_d) h1φ_pos.ne'
        convert hq using 1; simp only [Pi.add_apply, Pi.sub_apply]; field_simp [h1t.ne', h1φ_pos.ne']; ring
      have heq_d : g t ^ 2 + 2 * t * g t * deriv g t =
          4 * deriv φ (zOf t) / ((1 + t) ^ 2 * (1 + φ (zOf t)) ^ 2) :=
        (hd1.congr_of_eventuallyEq hev.symm).unique hd2
      rw [heq_d]
      have hdp := hφ_deriv_pos (zOf t) hz_cond.1 (Or.inl hz_ltb)
      positivity
  exact ⟨hconj, hτ_cd, hdet_pos⟩

/-- Northern cap latitude map `z ↦ neckLatNorth (2 z - 1)` mapping `(9/16, 1]` smoothly onto `(-1/2, 1]`. -/
def doubleCapLatNorth (z : ℝ) : ℝ := neckLatNorth (2 * z - 1)

lemma contDiff_doubleCapLatNorth : ContDiff ℝ ∞ doubleCapLatNorth :=
  contDiff_neckLatNorth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma deriv_doubleCapLatNorth_ge_two (z : ℝ) : 2 ≤ deriv doubleCapLatNorth z := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have h2 : HasDerivAt neckLatNorth (deriv neckLatNorth (2 * z - 1)) (2 * z - 1) :=
    (contDiff_neckLatNorth.differentiable (by simp) _).hasDerivAt
  change 2 ≤ deriv (neckLatNorth ∘ fun t : ℝ => 2 * t - 1) z
  rw [(h2.comp z h1).deriv]
  linarith [deriv_neckLatNorth_ge_one (2 * z - 1)]

lemma strictMono_doubleCapLatNorth : StrictMono doubleCapLatNorth :=
  strictMono_of_deriv_pos fun z => by linarith [deriv_doubleCapLatNorth_ge_two z]

lemma doubleCapLatNorth_of_le {z : ℝ} (hz : z ≤ 11 / 16) : doubleCapLatNorth z = 4 * z - 11 / 4 := by
  unfold doubleCapLatNorth; rw [neckLatNorth_of_le (by linarith)]; ring

lemma doubleCapLatNorth_of_ge {z : ℝ} (hz : 7 / 8 ≤ z) : doubleCapLatNorth z = 2 * z - 1 := by
  unfold doubleCapLatNorth; rw [neckLatNorth_of_ge (by linarith)]

/-- Smooth radial scaling factor for `doubleCapNorth`: equals `√(4 z / (1 + z))` for `z ≥ 7/8`
(removable singularity at `z = 1` resolved cleanly!) and `√((1 - doubleCapLatNorth z²) / (1 - z²))`
for `z < 7/8`. Smooth and strictly positive on ALL of `(9/16, ∞)`. -/
def doubleCapScaleNorth (z : ℝ) : ℝ :=
  if 7 / 8 ≤ z then Real.sqrt (4 * z / (1 + z))
  else Real.sqrt ((1 - doubleCapLatNorth z ^ 2) / (1 - z ^ 2))

lemma doubleCapScaleNorth_pos {z : ℝ} (hz : 9 / 16 < z) : 0 < doubleCapScaleNorth z := by
  unfold doubleCapScaleNorth; split_ifs with h78
  · exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  · push Not at h78
    have hlo : -1 / 2 < doubleCapLatNorth z := by
      have h := strictMono_doubleCapLatNorth hz
      rw [doubleCapLatNorth_of_le (by norm_num)] at h; linarith
    have hhi : doubleCapLatNorth z < 3 / 4 := by
      have h := strictMono_doubleCapLatNorth h78
      rw [doubleCapLatNorth_of_ge le_rfl] at h; linarith
    exact Real.sqrt_pos.mpr (div_pos (by nlinarith) (by nlinarith))

lemma doubleCapScaleNorth_sq {z : ℝ} (hz : 9 / 16 < z) (hz_le : z ≤ 1) :
    doubleCapScaleNorth z ^ 2 * (1 - z ^ 2) = 1 - doubleCapLatNorth z ^ 2 := by
  unfold doubleCapScaleNorth; split_ifs with h78
  · rw [doubleCapLatNorth_of_ge h78, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
    have h1z : (1 + z) ≠ 0 := by linarith
    field_simp [h1z]; ring
  · push Not at h78
    have hlo : -1 / 2 < doubleCapLatNorth z := by
      have h := strictMono_doubleCapLatNorth hz
      rw [doubleCapLatNorth_of_le (by norm_num)] at h; linarith
    have hhi : doubleCapLatNorth z < 3 / 4 := by
      have h := strictMono_doubleCapLatNorth h78
      rw [doubleCapLatNorth_of_ge le_rfl] at h; linarith
    have h1z : 0 < 1 - z ^ 2 := by nlinarith
    rw [Real.sq_sqrt (div_nonneg (by nlinarith) h1z.le), div_mul_cancel₀ _ h1z.ne']

lemma contDiffAt_doubleCapScaleNorth {z : ℝ} (hz : 9 / 16 < z) :
    ContDiffAt ℝ ∞ doubleCapScaleNorth z := by
  by_cases h78 : 7 / 8 < z
  · have hev : doubleCapScaleNorth =ᶠ[𝓝 z] fun t => Real.sqrt (4 * t / (1 + t)) := by
      filter_upwards [Ioi_mem_nhds h78] with t ht
      have htle : (7 / 8 : ℝ) ≤ t := (mem_Ioi.mp ht).le
      simp [doubleCapScaleNorth, htle]
    have hq : ContDiffAt ℝ ∞ (fun t : ℝ => 4 * t / (1 + t)) z :=
      (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) (by linarith)
    exact (hq.sqrt (div_pos (by linarith) (by linarith)).ne').congr_of_eventuallyEq hev
  · push Not at h78
    have hopen : Ioo (9 / 16 : ℝ) (15 / 16) ∈ 𝓝 z := isOpen_Ioo.mem_nhds ⟨hz, by linarith⟩
    have hev : doubleCapScaleNorth =ᶠ[𝓝 z]
        fun t => Real.sqrt ((1 - doubleCapLatNorth t ^ 2) / (1 - t ^ 2)) := by
      filter_upwards [hopen] with t ⟨ht0, ht1⟩
      unfold doubleCapScaleNorth; split_ifs with hge
      · congr 1; rw [doubleCapLatNorth_of_ge hge]
        have h1 : (1 + t) ≠ 0 := by linarith
        have h2 : (1 - t ^ 2) ≠ 0 := by nlinarith
        field_simp [h1, h2]; ring
      · rfl
    have hlo : -1 / 2 < doubleCapLatNorth z := by
      have h := strictMono_doubleCapLatNorth hz
      rw [doubleCapLatNorth_of_le (by norm_num)] at h; linarith
    have hhi : doubleCapLatNorth z ≤ 3 / 4 := by
      have h := strictMono_doubleCapLatNorth.monotone h78
      rw [doubleCapLatNorth_of_ge le_rfl] at h; linarith
    have h1z : 0 < 1 - z ^ 2 := by nlinarith
    have hnum : 0 < 1 - doubleCapLatNorth z ^ 2 := by nlinarith
    have hq : ContDiffAt ℝ ∞ (fun t : ℝ => (1 - doubleCapLatNorth t ^ 2) / (1 - t ^ 2)) z :=
      (contDiffAt_const.sub (contDiff_doubleCapLatNorth.contDiffAt.pow 2)).div
        (contDiffAt_const.sub (contDiffAt_id.pow 2)) h1z.ne'
    exact (hq.sqrt (div_pos hnum h1z).ne').congr_of_eventuallyEq hev

/-- Northern cap sphere map `doubleCapNorth : Euc 3 → Euc 3` mapping `S² ∩ {z > 9/16}`
diffeomorphically onto `S² ∩ {z' > -1/2}` (and `{z > 5/8}` onto `{z' > -1/4}`). -/
def doubleCapNorth (w : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![doubleCapScaleNorth (w 2) * w 0, doubleCapScaleNorth (w 2) * w 1, doubleCapLatNorth (w 2)]

lemma doubleCapNorth_mem_sphere {w : SphereS2} (hw : 9 / 16 < w.1 2) :
    doubleCapNorth w.1 ∈ SphereS2 := by
  have hw2_le : w.1 2 ≤ 1 := (abs_le.mp (by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 (2 : Fin 3)).trans
      (mem_sphere_zero_iff_norm.mp w.2).le)).2
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [doubleCapNorth, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsum : (doubleCapScaleNorth (w.1 2) * w.1 0) ^ 2 + (doubleCapScaleNorth (w.1 2) * w.1 1) ^ 2 +
      doubleCapLatNorth (w.1 2) ^ 2 = 1 := by
    have hfac : (doubleCapScaleNorth (w.1 2) * w.1 0) ^ 2 + (doubleCapScaleNorth (w.1 2) * w.1 1) ^ 2 =
        doubleCapScaleNorth (w.1 2) ^ 2 * (1 - w.1 2 ^ 2) := by rw [← hw_sq]; ring
    rw [hfac, doubleCapScaleNorth_sq hw hw2_le]; ring
  rw [hsum, Real.sqrt_one]

lemma contDiffAt_doubleCapNorth {w : Euc 3} (hw : 9 / 16 < w 2) :
    ContDiffAt ℝ ∞ doubleCapNorth w := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hsc : ContDiffAt ℝ ∞ (fun x : Euc 3 => doubleCapScaleNorth (x 2)) w :=
    ContDiffAt.comp (g := doubleCapScaleNorth) (f := fun x : Euc 3 => x 2) w
      (contDiffAt_doubleCapScaleNorth hw) (hc 2)
  have hlat : ContDiffAt ℝ ∞ (fun x : Euc 3 => doubleCapLatNorth (x 2)) w :=
    ContDiffAt.comp (g := doubleCapLatNorth) (f := fun x : Euc 3 => x 2) w
      contDiff_doubleCapLatNorth.contDiffAt (hc 2)
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 =>
      ![doubleCapScaleNorth (x 2) * x 0, doubleCapScaleNorth (x 2) * x 1, doubleCapLatNorth (x 2)]) w :=
    contDiffAt_pi.mpr fun i => match i with | 0 => hsc.mul (hc 0) | 1 => hsc.mul (hc 1) | 2 => hlat
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w hpi

/-- Southern cap sphere map `doubleCapSouth := reflectZ ∘ doubleCapNorth ∘ reflectZ` mapping
`S² ∩ {z < -9/16}` diffeomorphically onto `S² ∩ {z' < 1/2}` (and `{z < -5/8}` onto `{z' < 1/4}`). -/
def doubleCapSouth (w : Euc 3) : Euc 3 :=
  reflectZEuc3CLE (doubleCapNorth (reflectZEuc3CLE w))

lemma doubleCapSouth_mem_sphere {w : SphereS2} (hw : w.1 2 < -9 / 16) :
    doubleCapSouth w.1 ∈ SphereS2 := by
  have hr : 9 / 16 < (reflectZSphereS2 w).1 2 := by
    change 9 / 16 < -w.1 2; linarith
  have h1 := doubleCapNorth_mem_sphere hr
  have h2 := (reflectZSphereS2 ⟨doubleCapNorth (reflectZSphereS2 w).1, h1⟩).2
  exact h2

lemma contDiffAt_doubleCapSouth {w : Euc 3} (hw : w 2 < -9 / 16) :
    ContDiffAt ℝ ∞ doubleCapSouth w := by
  have hr : 9 / 16 < (reflectZEuc3CLE w) 2 := by change 9 / 16 < -w 2; linarith
  exact reflectZEuc3CLE.contDiff.contDiffAt.comp w
    ((contDiffAt_doubleCapNorth hr).comp w reflectZEuc3CLE.contDiff.contDiffAt)

/-- Middle belt scaling factor `√((1 - 4 z²) / (1 - z²))`, smooth and positive on `|z| < 7/16`. -/
def doubleBeltScale (z : ℝ) : ℝ := Real.sqrt ((1 - 4 * z ^ 2) / (1 - z ^ 2))

lemma doubleBeltScale_pos {z : ℝ} (hz : |z| < 7 / 16) : 0 < doubleBeltScale z := by
  have h := abs_lt.mp hz
  exact Real.sqrt_pos.mpr (div_pos (by nlinarith) (by nlinarith))

lemma doubleBeltScale_sq {z : ℝ} (hz : |z| < 7 / 16) :
    doubleBeltScale z ^ 2 * (1 - z ^ 2) = 1 - (2 * z) ^ 2 := by
  have h := abs_lt.mp hz
  have h1z : 0 < 1 - z ^ 2 := by nlinarith
  have hnum : 0 < 1 - 4 * z ^ 2 := by nlinarith
  unfold doubleBeltScale
  rw [Real.sq_sqrt (div_nonneg hnum.le h1z.le), div_mul_cancel₀ _ h1z.ne']; ring

lemma contDiffAt_doubleBeltScale {z : ℝ} (hz : |z| < 7 / 16) :
    ContDiffAt ℝ ∞ doubleBeltScale z := by
  have h := abs_lt.mp hz
  have h1z : 0 < 1 - z ^ 2 := by nlinarith
  have hnum : 0 < 1 - 4 * z ^ 2 := by nlinarith
  have hq : ContDiffAt ℝ ∞ (fun t : ℝ => (1 - 4 * t ^ 2) / (1 - t ^ 2)) z :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).div
      (contDiffAt_const.sub (contDiffAt_id.pow 2)) h1z.ne'
  exact hq.sqrt (div_pos hnum h1z).ne'

/-- Middle belt sphere map `doubleBeltMid : Euc 3 → Euc 3` mapping `S² ∩ {|z| < 7/16}`
diffeomorphically onto `S² ∩ {|z'| < 7/8}` (and `{|z| < 3/8}` onto `{|z'| < 3/4}`). -/
def doubleBeltMid (w : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![doubleBeltScale (w 2) * w 0, doubleBeltScale (w 2) * w 1, 2 * w 2]

lemma doubleBeltMid_mem_sphere {w : SphereS2} (hw : |w.1 2| < 7 / 16) :
    doubleBeltMid w.1 ∈ SphereS2 := by
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsum : (doubleBeltScale (w.1 2) * w.1 0) ^ 2 + (doubleBeltScale (w.1 2) * w.1 1) ^ 2 +
      (2 * w.1 2) ^ 2 = 1 := by
    have hfac : (doubleBeltScale (w.1 2) * w.1 0) ^ 2 + (doubleBeltScale (w.1 2) * w.1 1) ^ 2 =
        doubleBeltScale (w.1 2) ^ 2 * (1 - w.1 2 ^ 2) := by rw [← hw_sq]; ring
    rw [hfac, doubleBeltScale_sq hw]; ring
  rw [hsum, Real.sqrt_one]

lemma contDiffAt_doubleBeltMid {w : Euc 3} (hw : |w 2| < 7 / 16) :
    ContDiffAt ℝ ∞ doubleBeltMid w := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hsc : ContDiffAt ℝ ∞ (fun x : Euc 3 => doubleBeltScale (x 2)) w :=
    ContDiffAt.comp (g := doubleBeltScale) (f := fun x : Euc 3 => x 2) w
      (contDiffAt_doubleBeltScale hw) (hc 2)
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 =>
      ![doubleBeltScale (x 2) * x 0, doubleBeltScale (x 2) * x 1, 2 * x 2]) w :=
    contDiffAt_pi.mpr fun i => match i with
      | 0 => hsc.mul (hc 0) | 1 => hsc.mul (hc 1) | 2 => contDiffAt_const.mul (hc 2)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w hpi

/-- Shifted smooth framed neck model `neckModelMapZ c ε : Euc 3 × Euc 2 → Euc4` centered at
latitude `z = c` (with `z_loc = 2 (u 2 - c)`). Smooth wherever `u 0 ^ 2 + u 1 ^ 2 > 0`. -/
noncomputable def neckModelMapZ (c ε : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let z := 2 * (p.1 2 - c)
  let sp := Real.sqrt ((32 * z) ^ 2 + (deriv neckH z) ^ 2)
  let nr := -(deriv neckH z) / sp
  let nh := (32 * z) / sp
  let ρ := Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2)
  let rad := neckR z + ε * p.2 1 * nr
  WithLp.toLp 2 ![rad * (p.1 0 / ρ), rad * (p.1 1 / ρ), ε * p.2 0, neckH z + ε * p.2 1 * nh]

lemma contDiffAt_neckModelMapZ (c ε : ℝ) {p : Euc 3 × Euc 2} (hρ_pos : 0 < p.1 0 ^ 2 + p.1 1 ^ 2) :
    ContDiffAt ℝ ∞ (neckModelMapZ c ε) p := by
  have hw : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => q.1 j) p := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp p contDiffAt_fst
  have hv : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => q.2 j) p := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp p contDiffAt_snd
  have hz : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => 2 * (q.1 2 - c)) p :=
    contDiffAt_const.mul ((hw 2).sub contDiffAt_const)
  have hdH : ContDiff ℝ ∞ (deriv neckH) := contDiff_neckH.deriv'
  have hsp : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
      Real.sqrt ((32 * (2 * (q.1 2 - c))) ^ 2 + (deriv neckH (2 * (q.1 2 - c))) ^ 2)) p := by
    have hinner : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
        (32 * (2 * (q.1 2 - c))) ^ 2 + (deriv neckH (2 * (q.1 2 - c))) ^ 2) p :=
      ((contDiffAt_const.mul hz).pow 2).add
        ((ContDiffAt.comp (g := deriv neckH) (f := fun q : Euc 3 × Euc 2 => 2 * (q.1 2 - c)) p
          hdH.contDiffAt hz).pow 2)
    exact hinner.sqrt (neckProfile_speed_pos (2 * (p.1 2 - c))).ne'
  have hsp_ne : Real.sqrt ((32 * (2 * (p.1 2 - c))) ^ 2 + (deriv neckH (2 * (p.1 2 - c))) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (neckProfile_speed_pos (2 * (p.1 2 - c)))).ne'
  have hnr : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
      -(deriv neckH (2 * (q.1 2 - c))) /
        Real.sqrt ((32 * (2 * (q.1 2 - c))) ^ 2 + (deriv neckH (2 * (q.1 2 - c))) ^ 2)) p :=
    (ContDiffAt.comp (g := deriv neckH) (f := fun q : Euc 3 × Euc 2 => 2 * (q.1 2 - c)) p
      hdH.contDiffAt hz).neg.div hsp hsp_ne
  have hnh : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
      (32 * (2 * (q.1 2 - c))) /
        Real.sqrt ((32 * (2 * (q.1 2 - c))) ^ 2 + (deriv neckH (2 * (q.1 2 - c))) ^ 2)) p :=
    (contDiffAt_const.mul hz).div hsp hsp_ne
  have hρ : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => Real.sqrt (q.1 0 ^ 2 + q.1 1 ^ 2)) p :=
    (((hw 0).pow 2).add ((hw 1).pow 2)).sqrt hρ_pos.ne'
  have hρ_ne : Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
  have hR : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => neckR (2 * (q.1 2 - c))) p :=
    ContDiffAt.comp (g := neckR) (f := fun q : Euc 3 × Euc 2 => 2 * (q.1 2 - c)) p
      contDiff_neckR.contDiffAt hz
  have hH : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => neckH (2 * (q.1 2 - c))) p :=
    ContDiffAt.comp (g := neckH) (f := fun q : Euc 3 × Euc 2 => 2 * (q.1 2 - c)) p
      contDiff_neckH.contDiffAt hz
  have hrad : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
      neckR (2 * (q.1 2 - c)) + ε * q.2 1 *
        (-(deriv neckH (2 * (q.1 2 - c))) /
          Real.sqrt ((32 * (2 * (q.1 2 - c))) ^ 2 + (deriv neckH (2 * (q.1 2 - c))) ^ 2))) p :=
    hR.add (((contDiffAt_const (c := ε)).mul (hv 1)).mul hnr)
  have hpi : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => fun i : Fin 4 => neckModelMapZ c ε q i) p := by
    refine contDiffAt_pi.mpr fun i => ?_
    match i with
    | 0 => exact hrad.mul ((hw 0).div hρ hρ_ne)
    | 1 => exact hrad.mul ((hw 1).div hρ hρ_ne)
    | 2 => exact (contDiffAt_const (c := ε)).mul (hv 0)
    | 3 => exact hH.add (((contDiffAt_const (c := ε)).mul (hv 1)).mul hnh)
  have hEq : neckModelMapZ c ε = fun q => WithLp.toLp 2 (fun i : Fin 4 => neckModelMapZ c ε q i) := by
    funext q; ext i; rfl
  rw [hEq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp p hpi

/-- Closed southern spherical cap of `G` (`z ∈ [-1, -1/2]`), parametrized by `w : ClosedD2`. -/
def southCapDisk (w : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![Real.sqrt (3 / 4) * w 0, Real.sqrt (3 / 4) * w 1,
    -Real.sqrt (1 - (3 / 4) * (w 0 ^ 2 + w 1 ^ 2))]

lemma southCapDisk_mem_sphere (w : ClosedD2) : southCapDisk w.1 ∈ SphereS2 := by
  have hw : w.1 0 ^ 2 + w.1 1 ^ 2 ≤ 1 := by
    have h := mem_closedBall_zero_iff.mp w.2
    have h2 : ‖w.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w.1]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have harg : 0 ≤ 1 - (3 / 4) * (w.1 0 ^ 2 + w.1 1 ^ 2) := by linarith
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [southCapDisk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, neg_sq]
  rw [Real.sq_sqrt harg]
  have hsum : (Real.sqrt (3 / 4) * w.1 0) ^ 2 + (Real.sqrt (3 / 4) * w.1 1) ^ 2 +
      (1 - 3 / 4 * (w.1 0 ^ 2 + w.1 1 ^ 2)) = 1 := by
    have hs : Real.sqrt (3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt (3 / 4) * w.1 0) ^ 2 + (Real.sqrt (3 / 4) * w.1 1) ^ 2 +
          (1 - 3 / 4 * (w.1 0 ^ 2 + w.1 1 ^ 2))
        = Real.sqrt (3 / 4) ^ 2 * (w.1 0 ^ 2 + w.1 1 ^ 2) + (1 - 3 / 4 * (w.1 0 ^ 2 + w.1 1 ^ 2)) := by ring
      _ = 1 := by rw [hs]; ring
  rw [hsum, Real.sqrt_one]

/-- Closed northern polar cap of `L` (`z ∈ [7/8, 1]`), parametrized by `w : ClosedD2`. -/
def northCapDiskL (w : Euc 2) : Euc 3 :=
  WithLp.toLp 2 ![Real.sqrt (15 / 64) * w 0, Real.sqrt (15 / 64) * w 1,
    Real.sqrt (1 - (15 / 64) * (w 0 ^ 2 + w 1 ^ 2))]

lemma northCapDiskL_mem_sphere (w : ClosedD2) : northCapDiskL w.1 ∈ SphereS2 := by
  have hw : w.1 0 ^ 2 + w.1 1 ^ 2 ≤ 1 := by
    have h := mem_closedBall_zero_iff.mp w.2
    have h2 : ‖w.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w.1]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have harg : 0 ≤ 1 - (15 / 64) * (w.1 0 ^ 2 + w.1 1 ^ 2) := by linarith
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [northCapDiskL, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt harg]
  have hsum : (Real.sqrt (15 / 64) * w.1 0) ^ 2 + (Real.sqrt (15 / 64) * w.1 1) ^ 2 +
      (1 - 15 / 64 * (w.1 0 ^ 2 + w.1 1 ^ 2)) = 1 := by
    have hs : Real.sqrt (15 / 64) ^ 2 = 15 / 64 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt (15 / 64) * w.1 0) ^ 2 + (Real.sqrt (15 / 64) * w.1 1) ^ 2 +
          (1 - 15 / 64 * (w.1 0 ^ 2 + w.1 1 ^ 2))
        = Real.sqrt (15 / 64) ^ 2 * (w.1 0 ^ 2 + w.1 1 ^ 2) + (1 - 15 / 64 * (w.1 0 ^ 2 + w.1 1 ^ 2)) := by ring
      _ = 1 := by rw [hs]; ring
  rw [hsum, Real.sqrt_one]

/-- Closed southern polar cap of `L` (`z ∈ [-1, -7/8]`), parametrized by `w : ClosedD2`. -/
def southCapDiskL (w : Euc 2) : Euc 3 := reflectZEuc3CLE (northCapDiskL w)

lemma southCapDiskL_mem_sphere (w : ClosedD2) : southCapDiskL w.1 ∈ SphereS2 :=
  (reflectZSphereS2 ⟨northCapDiskL w.1, northCapDiskL_mem_sphere w⟩).2

/-- **Symmetric 3-Zone Double-Tubed Annular Framed Neck Data (`DoubleTubedAnnularNeckData`)**:
Glues a local Clifford dual `L : AnnularCInfFramedSphere M K` (middle belt `|z| < 3/8`) to two
opposite-sign parallel pushoffs `gPos := G.shiftFrame v₁ r₀ hr₀ hb₁` (north cap `z > 5/8`) and
`gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ` (south cap `z < -5/8`) of an arbitrary
(possibly **non-nullhomotopic**!) partner sphere `G : AnnularCInfFramedSphere M K`, along two
smooth framed ambient necks `ψ₁, ψ₂ : Euc4 → M` centered at `z = ±1/2`, together with the 4 solid
cap matching identities enabling the explicit 3-stage nullhomotopy contraction of Part 3C! -/
structure DoubleTubedAnnularNeckData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (L G : AnnularCInfFramedSphere M K)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1) where
  ε₁ : ℝ
  hε₁_pos : 0 < ε₁
  hε₁_le : ε₁ ≤ 1 / 4
  ε₂ : ℝ
  hε₂_pos : 0 < ε₂
  hε₂_le : ε₂ ≤ 1 / 4
  ψ₁ : Euc4 → M
  contMDiff_ψ₁ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ₁
  ψ₂ : Euc4 → M
  contMDiff_ψ₂ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ₂
  neck₁_disj_K : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - 1 / 2| ≤ 1 / 8 →
    ψ₁ (neckModelMapZ (1 / 2) ε₁ (p.1.1, p.2.1)) ∉ K
  neck₂_disj_K : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 + 1 / 2| ≤ 1 / 8 →
    ψ₂ (neckModelMapZ (-1 / 2) ε₂ (p.1.1, p.2.1)) ∉ K
  neck₁_loc_inj : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - 1 / 2| ≤ 1 / 8 →
    ∃ U ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 =>
      ψ₁ (neckModelMapZ (1 / 2) ε₁ (q.1.1, q.2.1))) U
  neck₂_loc_inj : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 + 1 / 2| ≤ 1 / 8 →
    ∃ U ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 =>
      ψ₂ (neckModelMapZ (-1 / 2) ε₂ (q.1.1, q.2.1))) U
  neck₁_bij : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 - 1 / 2| ≤ 1 / 8 →
    Function.Bijective (fderiv ℝ
      (chartAt Euc4 (ψ₁ (neckModelMapZ (1 / 2) ε₁ (p.1.1, p.2.1))) ∘
        fun z : Euc4 => ψ₁ (neckModelMapZ (1 / 2) ε₁
          (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)))
      (euc2ProdToEuc4 (sphereLocalCoord4D p.1, p.2.1)))
  neck₂_bij : ∀ p : SphereS2 × ClosedD2, |p.1.1 2 + 1 / 2| ≤ 1 / 8 →
    Function.Bijective (fderiv ℝ
      (chartAt Euc4 (ψ₂ (neckModelMapZ (-1 / 2) ε₂ (p.1.1, p.2.1))) ∘
        fun z : Euc4 => ψ₂ (neckModelMapZ (-1 / 2) ε₂
          (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)))
      (euc2ProdToEuc4 (sphereLocalCoord4D p.1, p.2.1)))
  agree_north_top : ∀ p : Euc 3 × Euc 2, p.1 ∈ SphereS2 → 9 / 16 < p.1 2 → p.1 2 < 11 / 16 →
    (G.shiftFrame v₁ r₀ hr₀ hb₁).extMap (doubleCapNorth p.1, p.2) = ψ₁ (neckModelMapZ (1 / 2) ε₁ p)
  agree_north_bot : ∀ p : Euc 3 × Euc 2, p.1 ∈ SphereS2 → 5 / 16 < p.1 2 → p.1 2 < 7 / 16 →
    L.extMap (doubleBeltMid p.1, p.2) = ψ₁ (neckModelMapZ (1 / 2) ε₁ p)
  agree_south_top : ∀ p : Euc 3 × Euc 2, p.1 ∈ SphereS2 → -7 / 16 < p.1 2 → p.1 2 < -5 / 16 →
    L.extMap (doubleBeltMid p.1, p.2) = ψ₂ (neckModelMapZ (-1 / 2) ε₂ p)
  agree_south_bot : ∀ p : Euc 3 × Euc 2, p.1 ∈ SphereS2 → -11 / 16 < p.1 2 → p.1 2 < -9 / 16 →
    (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ.extMap (doubleCapSouth p.1, p.2) =
      ψ₂ (neckModelMapZ (-1 / 2) ε₂ p)
  cap_gPos : ∀ w : ClosedD2,
    ψ₁ (WithLp.toLp 2 ![w.1 0, w.1 1, 0, -1]) =
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core ⟨southCapDisk w.1, southCapDisk_mem_sphere w⟩
  cap_L_north : ∀ w : ClosedD2,
    ψ₁ (WithLp.toLp 2 ![w.1 0, w.1 1, 0, 1]) =
      L.core ⟨northCapDiskL w.1, northCapDiskL_mem_sphere w⟩
  cap_L_south : ∀ w : ClosedD2,
    ψ₂ (WithLp.toLp 2 ![w.1 0, w.1 1, 0, -1]) =
      L.core ⟨southCapDiskL w.1, southCapDiskL_mem_sphere w⟩
  cap_gNeg : ∀ w : ClosedD2,
    ψ₂ (WithLp.toLp 2 ![w.1 0, w.1 1, 0, 1]) =
      (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ.core
        ⟨reflectZEuc3CLE (southCapDisk w.1), (reflectZSphereS2 ⟨southCapDisk w.1, southCapDisk_mem_sphere w⟩).2⟩

/-- Explicit raw `extMap` underlying `DoubleTubedAnnularNeckData.toAnnularCInfFramedSphere`. -/
noncomputable def DoubleTubedAnnularNeckData.extMapRaw
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂) (p : Euc 3 × Euc 2) : M :=
  let u := unitVec3 p.1
  if 5 / 8 < u 2 then (G.shiftFrame v₁ r₀ hr₀ hb₁).extMap (doubleCapNorth u, p.2)
  else if 3 / 8 ≤ u 2 then N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (u, p.2))
  else if -3 / 8 < u 2 then L.extMap (doubleBeltMid u, p.2)
  else if -5 / 8 ≤ u 2 then N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (u, p.2))
  else (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ.extMap (doubleCapSouth u, p.2)

lemma DoubleTubedAnnularNeckData.extMapRaw_eq_north
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0) (hz : 9 / 16 < (unitVec3 p.1) 2) :
    N.extMapRaw p = (G.shiftFrame v₁ r₀ hr₀ hb₁).extMap (doubleCapNorth (unitVec3 p.1), p.2) := by
  unfold DoubleTubedAnnularNeckData.extMapRaw; dsimp only
  split_ifs with h1 h2 h3 h4
  · rfl
  · exact (N.agree_north_top (unitVec3 p.1, p.2) (unitVec3_mem_sphere hp) hz (by linarith)).symm
  · linarith
  · linarith
  · linarith

lemma DoubleTubedAnnularNeckData.extMapRaw_eq_neck1
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0)
    (hz1 : 5 / 16 < (unitVec3 p.1) 2) (hz2 : (unitVec3 p.1) 2 < 11 / 16) :
    N.extMapRaw p = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (unitVec3 p.1, p.2)) := by
  unfold DoubleTubedAnnularNeckData.extMapRaw; dsimp only
  split_ifs with h1 h2 h3 h4
  · exact N.agree_north_top (unitVec3 p.1, p.2) (unitVec3_mem_sphere hp) (by linarith) hz2
  · rfl
  · exact N.agree_north_bot (unitVec3 p.1, p.2) (unitVec3_mem_sphere hp) hz1 (by linarith)
  · linarith
  · linarith

lemma DoubleTubedAnnularNeckData.extMapRaw_eq_mid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0)
    (hz1 : -7 / 16 < (unitVec3 p.1) 2) (hz2 : (unitVec3 p.1) 2 < 7 / 16) :
    N.extMapRaw p = L.extMap (doubleBeltMid (unitVec3 p.1), p.2) := by
  unfold DoubleTubedAnnularNeckData.extMapRaw; dsimp only
  split_ifs with h1 h2 h3 h4
  · linarith
  · exact (N.agree_north_bot (unitVec3 p.1, p.2) (unitVec3_mem_sphere hp) (by linarith) hz2).symm
  · rfl
  · exact (N.agree_south_top (unitVec3 p.1, p.2) (unitVec3_mem_sphere hp) hz1 (by linarith)).symm
  · linarith

lemma DoubleTubedAnnularNeckData.extMapRaw_eq_neck2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0)
    (hz1 : -11 / 16 < (unitVec3 p.1) 2) (hz2 : (unitVec3 p.1) 2 < -5 / 16) :
    N.extMapRaw p = N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (unitVec3 p.1, p.2)) := by
  unfold DoubleTubedAnnularNeckData.extMapRaw; dsimp only
  split_ifs with h1 h2 h3 h4
  · linarith
  · linarith
  · exact N.agree_south_top (unitVec3 p.1, p.2) (unitVec3_mem_sphere hp) (by linarith) hz2
  · rfl
  · exact N.agree_south_bot (unitVec3 p.1, p.2) (unitVec3_mem_sphere hp) hz1 (by linarith)

lemma DoubleTubedAnnularNeckData.extMapRaw_eq_south
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0) (hz : (unitVec3 p.1) 2 < -9 / 16) :
    N.extMapRaw p = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ.extMap (doubleCapSouth (unitVec3 p.1), p.2) := by
  unfold DoubleTubedAnnularNeckData.extMapRaw; dsimp only
  split_ifs with h1 h2 h3 h4
  · linarith
  · linarith
  · linarith
  · exact (N.agree_south_bot (unitVec3 p.1, p.2) (unitVec3_mem_sphere hp) (by linarith) hz).symm
  · rfl

/-- **Symmetric 3-Zone Double-Tubed `AnnularCInfFramedSphere` (`DoubleTubedAnnularNeckData.toAnnularCInfFramedSphere`)**:
Constructs `L #_{N₁} gPos #_{N₂} gNeg : AnnularCInfFramedSphere M K`, smooth on ALL of
`annularSphereDomain`, locally injective everywhere, and disjoint from `K`. -/
noncomputable def DoubleTubedAnnularNeckData.toAnnularCInfFramedSphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂) :
    AnnularCInfFramedSphere M K :=
  let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
  let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ
  have hAnn_open : IsOpen annularSphereDomain := isOpen_annularSphereDomain
  have hz_cont_ann : ContinuousOn (fun p : Euc 3 × Euc 2 => (unitVec3 p.1) 2) annularSphereDomain :=
    fun p hp => ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp p
      ((contDiffAt_unitVec3 hp.1).comp p contDiffAt_fst)).continuousAt.continuousWithinAt
  have hExt_md : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ N.extMapRaw annularSphereDomain := by
    intro p hp
    have hp_ne : p.1 ≠ 0 := hp.1
    have hunit_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => unitVec3 q.1) p :=
      (contDiffAt_unitVec3 hp_ne).comp p contDiffAt_fst
    by_cases hN : 9 / 16 < (unitVec3 p.1) 2
    · have hopen : IsOpen (annularSphereDomain ∩ {q : Euc 3 × Euc 2 | 9 / 16 < (unitVec3 q.1) 2}) :=
        hz_cont_ann.isOpen_inter_preimage hAnn_open isOpen_Ioi
      have hev : N.extMapRaw =ᶠ[𝓝 p] fun q => gPos.extMap (doubleCapNorth (unitVec3 q.1), q.2) := by
        filter_upwards [hopen.mem_nhds ⟨hp, hN⟩] with q ⟨hq, hqN⟩
        exact N.extMapRaw_eq_north hq.1 hqN
      have harg_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => (doubleCapNorth (unitVec3 q.1), q.2)) p :=
        (ContDiffAt.comp (g := doubleCapNorth) (f := fun q : Euc 3 × Euc 2 => unitVec3 q.1) p
          (contDiffAt_doubleCapNorth hN) hunit_cd).prodMk contDiffAt_snd
      have harg_mem : (doubleCapNorth (unitVec3 p.1), p.2) ∈ annularSphereDomain :=
        mem_annularSphereDomain_of_sphere
          ⟨doubleCapNorth (unitVec3 p.1), doubleCapNorth_mem_sphere (w := ⟨unitVec3 p.1, unitVec3_mem_sphere hp_ne⟩) hN⟩ p.2
      have hmd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun q => gPos.extMap (doubleCapNorth (unitVec3 q.1), q.2)) p :=
        (gPos.contMDiffOn_extMap.contMDiffAt (hAnn_open.mem_nhds harg_mem)).comp p harg_cd.contMDiffAt
      exact (hmd.congr_of_eventuallyEq hev).contMDiffWithinAt
    · by_cases hS : (unitVec3 p.1) 2 < -9 / 16
      · have hopen : IsOpen (annularSphereDomain ∩ {q : Euc 3 × Euc 2 | (unitVec3 q.1) 2 < -9 / 16}) :=
          hz_cont_ann.isOpen_inter_preimage hAnn_open isOpen_Iio
        have hev : N.extMapRaw =ᶠ[𝓝 p] fun q => gNeg.extMap (doubleCapSouth (unitVec3 q.1), q.2) := by
          filter_upwards [hopen.mem_nhds ⟨hp, hS⟩] with q ⟨hq, hqS⟩
          exact N.extMapRaw_eq_south hq.1 hqS
        have harg_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => (doubleCapSouth (unitVec3 q.1), q.2)) p :=
          (ContDiffAt.comp (g := doubleCapSouth) (f := fun q : Euc 3 × Euc 2 => unitVec3 q.1) p
            (contDiffAt_doubleCapSouth hS) hunit_cd).prodMk contDiffAt_snd
        have harg_mem : (doubleCapSouth (unitVec3 p.1), p.2) ∈ annularSphereDomain :=
          mem_annularSphereDomain_of_sphere
            ⟨doubleCapSouth (unitVec3 p.1), doubleCapSouth_mem_sphere (w := ⟨unitVec3 p.1, unitVec3_mem_sphere hp_ne⟩) hS⟩ p.2
        have hmd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
            (fun q => gNeg.extMap (doubleCapSouth (unitVec3 q.1), q.2)) p :=
          (gNeg.contMDiffOn_extMap.contMDiffAt (hAnn_open.mem_nhds harg_mem)).comp p harg_cd.contMDiffAt
        exact (hmd.congr_of_eventuallyEq hev).contMDiffWithinAt
      · push Not at hN hS
        by_cases hM : -7 / 16 < (unitVec3 p.1) 2 ∧ (unitVec3 p.1) 2 < 7 / 16
        · have hopen : IsOpen (annularSphereDomain ∩ {q : Euc 3 × Euc 2 | (unitVec3 q.1) 2 ∈ Ioo (-7 / 16 : ℝ) (7 / 16)}) :=
            hz_cont_ann.isOpen_inter_preimage hAnn_open isOpen_Ioo
          have hev : N.extMapRaw =ᶠ[𝓝 p] fun q => L.extMap (doubleBeltMid (unitVec3 q.1), q.2) := by
            filter_upwards [hopen.mem_nhds ⟨hp, hM⟩] with q ⟨hq, hqM⟩
            exact N.extMapRaw_eq_mid hq.1 hqM.1 hqM.2
          have habs : |(unitVec3 p.1) 2| < 7 / 16 := abs_lt.mpr ⟨by linarith [hM.1], hM.2⟩
          have harg_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => (doubleBeltMid (unitVec3 q.1), q.2)) p :=
            (ContDiffAt.comp (g := doubleBeltMid) (f := fun q : Euc 3 × Euc 2 => unitVec3 q.1) p
              (contDiffAt_doubleBeltMid habs) hunit_cd).prodMk contDiffAt_snd
          have harg_mem : (doubleBeltMid (unitVec3 p.1), p.2) ∈ annularSphereDomain :=
            mem_annularSphereDomain_of_sphere
              ⟨doubleBeltMid (unitVec3 p.1), doubleBeltMid_mem_sphere (w := ⟨unitVec3 p.1, unitVec3_mem_sphere hp_ne⟩) habs⟩ p.2
          have hmd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
              (fun q => L.extMap (doubleBeltMid (unitVec3 q.1), q.2)) p :=
            (L.contMDiffOn_extMap.contMDiffAt (hAnn_open.mem_nhds harg_mem)).comp p harg_cd.contMDiffAt
          exact (hmd.congr_of_eventuallyEq hev).contMDiffWithinAt
        · by_cases hpos : 0 ≤ (unitVec3 p.1) 2
          · have hlo : 5 / 16 < (unitVec3 p.1) 2 := by
              by_contra hle; push Not at hle; exact hM ⟨by linarith, by linarith⟩
            have hhi : (unitVec3 p.1) 2 < 11 / 16 := by linarith
            have hopen : IsOpen (annularSphereDomain ∩ {q : Euc 3 × Euc 2 | (unitVec3 q.1) 2 ∈ Ioo (5 / 16 : ℝ) (11 / 16)}) :=
              hz_cont_ann.isOpen_inter_preimage hAnn_open isOpen_Ioo
            have hev : N.extMapRaw =ᶠ[𝓝 p] fun q => N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (unitVec3 q.1, q.2)) := by
              filter_upwards [hopen.mem_nhds ⟨hp, ⟨hlo, hhi⟩⟩] with q ⟨hq, hq1, hq2⟩
              exact N.extMapRaw_eq_neck1 hq.1 hq1 hq2
            have hρ_pos : 0 < unitVec3 p.1 0 ^ 2 + unitVec3 p.1 1 ^ 2 := by
              rw [unitVec3_sq_xy hp_ne]; nlinarith
            have hnm_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
                neckModelMapZ (1 / 2) N.ε₁ (unitVec3 q.1, q.2)) p :=
              (contDiffAt_neckModelMapZ (1 / 2) N.ε₁ hρ_pos).comp p (hunit_cd.prodMk contDiffAt_snd)
            have hmd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
                (fun q => N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (unitVec3 q.1, q.2))) p :=
              (N.contMDiff_ψ₁.contMDiffAt).comp p hnm_cd.contMDiffAt
            exact (hmd.congr_of_eventuallyEq hev).contMDiffWithinAt
          · push Not at hpos
            have hhi : (unitVec3 p.1) 2 < -5 / 16 := by
              by_contra hge; push Not at hge; exact hM ⟨by linarith, by linarith⟩
            have hlo : -11 / 16 < (unitVec3 p.1) 2 := by linarith
            have hopen : IsOpen (annularSphereDomain ∩ {q : Euc 3 × Euc 2 | (unitVec3 q.1) 2 ∈ Ioo (-11 / 16 : ℝ) (-5 / 16)}) :=
              hz_cont_ann.isOpen_inter_preimage hAnn_open isOpen_Ioo
            have hev : N.extMapRaw =ᶠ[𝓝 p] fun q => N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (unitVec3 q.1, q.2)) := by
              filter_upwards [hopen.mem_nhds ⟨hp, ⟨hlo, hhi⟩⟩] with q ⟨hq, hq1, hq2⟩
              exact N.extMapRaw_eq_neck2 hq.1 hq1 hq2
            have hρ_pos : 0 < unitVec3 p.1 0 ^ 2 + unitVec3 p.1 1 ^ 2 := by
              rw [unitVec3_sq_xy hp_ne]; nlinarith
            have hnm_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
                neckModelMapZ (-1 / 2) N.ε₂ (unitVec3 q.1, q.2)) p :=
              (contDiffAt_neckModelMapZ (-1 / 2) N.ε₂ hρ_pos).comp p (hunit_cd.prodMk contDiffAt_snd)
            have hmd : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
                (fun q => N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (unitVec3 q.1, q.2))) p :=
              (N.contMDiff_ψ₂.contMDiffAt).comp p hnm_cd.contMDiffAt
            exact (hmd.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hfr_cont : Continuous (fun p : SphereS2 × ClosedD2 => N.extMapRaw (p.1.1, p.2.1)) :=
    hExt_md.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p => mem_annularSphereDomain_of_sphere p.1 p.2.1)
  { framing := ⟨fun p => N.extMapRaw (p.1.1, p.2.1), hfr_cont⟩
    disjoint_K := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
      have hu : unitVec3 p.1.1 = p.1.1 := unitVec3_of_mem_sphere p.1.2
      change N.extMapRaw (p.1.1, p.2.1) ∈ K at hK
      unfold DoubleTubedAnnularNeckData.extMapRaw at hK; dsimp only at hK; rw [hu] at hK
      split_ifs at hK with h1 h2 h3 h4
      · let w' : SphereS2 := ⟨doubleCapNorth p.1.1, doubleCapNorth_mem_sphere (by linarith)⟩
        rw [gPos.extMap_eq w' p.2] at hK
        exact Set.disjoint_left.mp gPos.disjoint_K ⟨(w', p.2), rfl⟩ hK
      · exact N.neck₁_disj_K p (abs_le.mpr ⟨by linarith, by linarith⟩) hK
      · let w' : SphereS2 := ⟨doubleBeltMid p.1.1, doubleBeltMid_mem_sphere (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
        rw [L.extMap_eq w' p.2] at hK
        exact Set.disjoint_left.mp L.disjoint_K ⟨(w', p.2), rfl⟩ hK
      · exact N.neck₂_disj_K p (abs_le.mpr ⟨by linarith, by linarith⟩) hK
      · let w' : SphereS2 := ⟨doubleCapSouth p.1.1, doubleCapSouth_mem_sphere (by linarith)⟩
        rw [gNeg.extMap_eq w' p.2] at hK
        exact Set.disjoint_left.mp gNeg.disjoint_K ⟨(w', p.2), rfl⟩ hK
    locally_injective := fun p => by
      have hz_cont_S : Continuous (fun q : SphereS2 × ClosedD2 => q.1.1 2) :=
        (PiLp.continuous_apply 2 _ 2).comp (continuous_subtype_val.comp continuous_fst)
      have hne_s : ∀ q : SphereS2, q.1 ≠ 0 := fun q h0 => by
        have hn := mem_sphere_zero_iff_norm.mp q.2; rw [h0, norm_zero] at hn; exact zero_ne_one hn
      by_cases hN : 9 / 16 < p.1.1 2
      · let gN : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
          if h : 9 / 16 < q.1.1 2 then (⟨doubleCapNorth q.1.1, doubleCapNorth_mem_sphere h⟩, q.2) else q
        obtain ⟨U, hU, hU_inj⟩ := gPos.locally_injective (gN p)
        have hopenN : IsOpen {q : SphereS2 × ClosedD2 | 9 / 16 < q.1.1 2} := isOpen_Ioi.preimage hz_cont_S
        have hgN_ca : ContinuousAt gN p := by
          have h1 : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gN q).1.1) p :=
            (ContinuousAt.comp (g := doubleCapNorth) (f := fun q : SphereS2 × ClosedD2 => q.1.1)
              (contDiffAt_doubleCapNorth hN).continuousAt
              (continuous_subtype_val.comp continuous_fst).continuousAt).congr
              (by filter_upwards [hopenN.mem_nhds hN] with q hq; dsimp only [gN]; rw [dite_eq_left hq]; rfl)
          have h2 : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gN q).2) p :=
            continuous_snd.continuousAt.congr
              (by filter_upwards [hopenN.mem_nhds hN] with q hq; dsimp only [gN]; rw [dite_eq_left hq])
          exact (Topology.IsInducing.subtypeVal'.continuousAt_iff.mpr h1).prodMk h2
        refine ⟨gN ⁻¹' U ∩ {q | 9 / 16 < q.1.1 2},
          Filter.inter_mem (hgN_ca.preimage_mem_nhds hU) (hopenN.mem_nhds hN), fun a ha b hb hEq => ?_⟩
        have haN : 9 / 16 < a.1.1 2 := ha.2
        have hbN : 9 / 16 < b.1.1 2 := hb.2
        have hEq' : gPos.framing (gN a) = gPos.framing (gN b) := by
          have ha' : N.extMapRaw (a.1.1, a.2.1) = gPos.framing (gN a) := by
            rw [N.extMapRaw_eq_north (hne_s a.1) (by rwa [unitVec3_of_mem_sphere a.1.2]),
              unitVec3_of_mem_sphere a.1.2]
            dsimp only [gN]; rw [dite_eq_left haN]
            exact gPos.extMap_eq ⟨doubleCapNorth a.1.1, doubleCapNorth_mem_sphere haN⟩ a.2
          have hb' : N.extMapRaw (b.1.1, b.2.1) = gPos.framing (gN b) := by
            rw [N.extMapRaw_eq_north (hne_s b.1) (by rwa [unitVec3_of_mem_sphere b.1.2]),
              unitVec3_of_mem_sphere b.1.2]
            dsimp only [gN]; rw [dite_eq_left hbN]
            exact gPos.extMap_eq ⟨doubleCapNorth b.1.1, doubleCapNorth_mem_sphere hbN⟩ b.2
          exact ha'.symm.trans (hEq.trans hb')
        have h1 := hU_inj ha.1 hb.1 hEq'
        have hv : a.2 = b.2 := by
          have h := congrArg Prod.snd h1
          dsimp only [gN] at h; rw [dite_eq_left haN, dite_eq_left hbN] at h; exact h
        have hw : doubleCapNorth a.1.1 = doubleCapNorth b.1.1 := by
          have h := congrArg (fun q : SphereS2 × ClosedD2 => q.1.1) h1
          dsimp only [gN] at h; rw [dite_eq_left haN, dite_eq_left hbN] at h; exact h
        have hz_eq : a.1.1 2 = b.1.1 2 :=
          strictMono_doubleCapLatNorth.injective (congrArg (fun x : Euc 3 => x 2) hw)
        have hsc_pos : 0 < doubleCapScaleNorth (a.1.1 2) := doubleCapScaleNorth_pos haN
        have hw0 : a.1.1 0 = b.1.1 0 := by
          have h := congrArg (fun x : Euc 3 => x 0) hw
          simp only [doubleCapNorth, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
          rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
        have hw1 : a.1.1 1 = b.1.1 1 := by
          have h := congrArg (fun x : Euc 3 => x 1) hw
          simp only [doubleCapNorth, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h
          rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
        exact Prod.ext (Subtype.ext (PiLp.ext fun i => match i with | 0 => hw0 | 1 => hw1 | 2 => hz_eq)) hv
      · by_cases hS : p.1.1 2 < -9 / 16
        · let gS : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
            if h : q.1.1 2 < -9 / 16 then (⟨doubleCapSouth q.1.1, doubleCapSouth_mem_sphere h⟩, q.2) else q
          obtain ⟨U, hU, hU_inj⟩ := gNeg.locally_injective (gS p)
          have hopenS : IsOpen {q : SphereS2 × ClosedD2 | q.1.1 2 < -9 / 16} := isOpen_Iio.preimage hz_cont_S
          have hgS_ca : ContinuousAt gS p := by
            have h1 : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gS q).1.1) p :=
              (ContinuousAt.comp (g := doubleCapSouth) (f := fun q : SphereS2 × ClosedD2 => q.1.1)
                (contDiffAt_doubleCapSouth hS).continuousAt
                (continuous_subtype_val.comp continuous_fst).continuousAt).congr
                (by filter_upwards [hopenS.mem_nhds hS] with q hq; dsimp only [gS]; rw [dite_eq_left hq]; rfl)
            have h2 : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gS q).2) p :=
              continuous_snd.continuousAt.congr
                (by filter_upwards [hopenS.mem_nhds hS] with q hq; dsimp only [gS]; rw [dite_eq_left hq])
            exact (Topology.IsInducing.subtypeVal'.continuousAt_iff.mpr h1).prodMk h2
          refine ⟨gS ⁻¹' U ∩ {q | q.1.1 2 < -9 / 16},
            Filter.inter_mem (hgS_ca.preimage_mem_nhds hU) (hopenS.mem_nhds hS), fun a ha b hb hEq => ?_⟩
          have haS : a.1.1 2 < -9 / 16 := ha.2
          have hbS : b.1.1 2 < -9 / 16 := hb.2
          have hEq' : gNeg.framing (gS a) = gNeg.framing (gS b) := by
            have ha' : N.extMapRaw (a.1.1, a.2.1) = gNeg.framing (gS a) := by
              rw [N.extMapRaw_eq_south (hne_s a.1) (by rwa [unitVec3_of_mem_sphere a.1.2]),
                unitVec3_of_mem_sphere a.1.2]
              dsimp only [gS]; rw [dite_eq_left haS]
              exact gNeg.extMap_eq ⟨doubleCapSouth a.1.1, doubleCapSouth_mem_sphere haS⟩ a.2
            have hb' : N.extMapRaw (b.1.1, b.2.1) = gNeg.framing (gS b) := by
              rw [N.extMapRaw_eq_south (hne_s b.1) (by rwa [unitVec3_of_mem_sphere b.1.2]),
                unitVec3_of_mem_sphere b.1.2]
              dsimp only [gS]; rw [dite_eq_left hbS]
              exact gNeg.extMap_eq ⟨doubleCapSouth b.1.1, doubleCapSouth_mem_sphere hbS⟩ b.2
            exact ha'.symm.trans (hEq.trans hb')
          have h1 := hU_inj ha.1 hb.1 hEq'
          have hv : a.2 = b.2 := by
            have h := congrArg Prod.snd h1
            dsimp only [gS] at h; rw [dite_eq_left haS, dite_eq_left hbS] at h; exact h
          have hwS : doubleCapSouth a.1.1 = doubleCapSouth b.1.1 := by
            have h := congrArg (fun q : SphereS2 × ClosedD2 => q.1.1) h1
            dsimp only [gS] at h; rw [dite_eq_left haS, dite_eq_left hbS] at h; exact h
          have hw : doubleCapNorth (reflectZEuc3CLE a.1.1) = doubleCapNorth (reflectZEuc3CLE b.1.1) :=
            reflectZEuc3CLE.injective hwS
          have hz_neg : -a.1.1 2 = -b.1.1 2 :=
            strictMono_doubleCapLatNorth.injective (congrArg (fun x : Euc 3 => x 2) hw)
          have hz_eq : a.1.1 2 = b.1.1 2 := by linarith
          have hsc_pos : 0 < doubleCapScaleNorth (-a.1.1 2) := doubleCapScaleNorth_pos (by linarith)
          have hw0 : a.1.1 0 = b.1.1 0 := by
            have h : doubleCapScaleNorth (-a.1.1 2) * a.1.1 0 = doubleCapScaleNorth (-b.1.1 2) * b.1.1 0 :=
              congrArg (fun x : Euc 3 => x 0) hw
            rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
          have hw1 : a.1.1 1 = b.1.1 1 := by
            have h : doubleCapScaleNorth (-a.1.1 2) * a.1.1 1 = doubleCapScaleNorth (-b.1.1 2) * b.1.1 1 :=
              congrArg (fun x : Euc 3 => x 1) hw
            rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
          exact Prod.ext (Subtype.ext (PiLp.ext fun i => match i with | 0 => hw0 | 1 => hw1 | 2 => hz_eq)) hv
        · push Not at hN hS
          by_cases hM : -7 / 16 < p.1.1 2 ∧ p.1.1 2 < 7 / 16
          · let gM : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
              if h : |q.1.1 2| < 7 / 16 then (⟨doubleBeltMid q.1.1, doubleBeltMid_mem_sphere h⟩, q.2) else q
            obtain ⟨U, hU, hU_inj⟩ := L.locally_injective (gM p)
            have hopenM : IsOpen {q : SphereS2 × ClosedD2 | |q.1.1 2| < 7 / 16} :=
              isOpen_lt (continuous_abs.comp hz_cont_S) continuous_const
            have habs_p : |p.1.1 2| < 7 / 16 := abs_lt.mpr ⟨by linarith [hM.1], hM.2⟩
            have hgM_ca : ContinuousAt gM p := by
              have h1 : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gM q).1.1) p :=
                (ContinuousAt.comp (g := doubleBeltMid) (f := fun q : SphereS2 × ClosedD2 => q.1.1)
                  (contDiffAt_doubleBeltMid habs_p).continuousAt
                  (continuous_subtype_val.comp continuous_fst).continuousAt).congr
                  (by filter_upwards [hopenM.mem_nhds habs_p] with q hq; dsimp only [gM]; rw [dite_eq_left hq]; rfl)
              have h2 : ContinuousAt (fun q : SphereS2 × ClosedD2 => (gM q).2) p :=
                continuous_snd.continuousAt.congr
                  (by filter_upwards [hopenM.mem_nhds habs_p] with q hq; dsimp only [gM]; rw [dite_eq_left hq])
              exact (Topology.IsInducing.subtypeVal'.continuousAt_iff.mpr h1).prodMk h2
            refine ⟨gM ⁻¹' U ∩ {q | |q.1.1 2| < 7 / 16},
              Filter.inter_mem (hgM_ca.preimage_mem_nhds hU) (hopenM.mem_nhds habs_p), fun a ha b hb hEq => ?_⟩
            have haM : |a.1.1 2| < 7 / 16 := ha.2
            have hbM : |b.1.1 2| < 7 / 16 := hb.2
            have hEq' : L.framing (gM a) = L.framing (gM b) := by
              have ha' : N.extMapRaw (a.1.1, a.2.1) = L.framing (gM a) := by
                have ha' := abs_lt.mp haM
                rw [N.extMapRaw_eq_mid (hne_s a.1) (by rw [unitVec3_of_mem_sphere a.1.2]; linarith [ha'.1])
                  (by rw [unitVec3_of_mem_sphere a.1.2]; exact ha'.2), unitVec3_of_mem_sphere a.1.2]
                dsimp only [gM]; rw [dif_pos haM]
                exact L.extMap_eq ⟨doubleBeltMid a.1.1, doubleBeltMid_mem_sphere haM⟩ a.2
              have hb' : N.extMapRaw (b.1.1, b.2.1) = L.framing (gM b) := by
                have hb' := abs_lt.mp hbM
                rw [N.extMapRaw_eq_mid (hne_s b.1) (by rw [unitVec3_of_mem_sphere b.1.2]; linarith [hb'.1])
                  (by rw [unitVec3_of_mem_sphere b.1.2]; exact hb'.2), unitVec3_of_mem_sphere b.1.2]
                dsimp only [gM]; rw [dif_pos hbM]
                exact L.extMap_eq ⟨doubleBeltMid b.1.1, doubleBeltMid_mem_sphere hbM⟩ b.2
              exact ha'.symm.trans (hEq.trans hb')
            have h1 := hU_inj ha.1 hb.1 hEq'
            have hv : a.2 = b.2 := by
              have h := congrArg Prod.snd h1
              dsimp only [gM] at h; rw [dite_eq_left haM, dite_eq_left hbM] at h; exact h
            have hw : doubleBeltMid a.1.1 = doubleBeltMid b.1.1 := by
              have h := congrArg (fun q : SphereS2 × ClosedD2 => q.1.1) h1
              dsimp only [gM] at h; rw [dite_eq_left haM, dite_eq_left hbM] at h; exact h
            have hz_eq : a.1.1 2 = b.1.1 2 := by
              have h := congrArg (fun x : Euc 3 => x 2) hw
              simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons,
                Matrix.tail_cons] at h; linarith
            have hsc_pos : 0 < doubleBeltScale (a.1.1 2) := doubleBeltScale_pos haM
            have hw0 : a.1.1 0 = b.1.1 0 := by
              have h := congrArg (fun x : Euc 3 => x 0) hw
              simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
              rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
            have hw1 : a.1.1 1 = b.1.1 1 := by
              have h := congrArg (fun x : Euc 3 => x 1) hw
              simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h
              rw [hz_eq] at h; exact mul_left_cancel₀ (hz_eq ▸ hsc_pos).ne' h
            exact Prod.ext (Subtype.ext (PiLp.ext fun i => match i with | 0 => hw0 | 1 => hw1 | 2 => hz_eq)) hv
          · by_cases hpos : 0 ≤ p.1.1 2
            · have hlo : 7 / 16 ≤ p.1.1 2 := by
                by_contra hlt; push Not at hlt; exact hM ⟨by linarith, hlt⟩
              obtain ⟨U, hU, hU_inj⟩ := N.neck₁_loc_inj p (abs_le.mpr ⟨by linarith, by linarith⟩)
              have hopen1 : IsOpen {q : SphereS2 × ClosedD2 | 5 / 16 < q.1.1 2 ∧ q.1.1 2 < 11 / 16} :=
                (isOpen_Ioo (a := (5 / 16 : ℝ)) (b := 11 / 16)).preimage hz_cont_S
              refine ⟨U ∩ {q | 5 / 16 < q.1.1 2 ∧ q.1.1 2 < 11 / 16},
                Filter.inter_mem hU (hopen1.mem_nhds ⟨by linarith, by linarith⟩), fun a ha b hb hEq => ?_⟩
              refine hU_inj ha.1 hb.1 ?_
              have ha' := N.extMapRaw_eq_neck1 (p := (a.1.1, a.2.1)) (hne_s a.1)
                (by rw [unitVec3_of_mem_sphere a.1.2]; exact ha.2.1)
                (by rw [unitVec3_of_mem_sphere a.1.2]; exact ha.2.2)
              have hb' := N.extMapRaw_eq_neck1 (p := (b.1.1, b.2.1)) (hne_s b.1)
                (by rw [unitVec3_of_mem_sphere b.1.2]; exact hb.2.1)
                (by rw [unitVec3_of_mem_sphere b.1.2]; exact hb.2.2)
              rw [unitVec3_of_mem_sphere a.1.2] at ha'
              rw [unitVec3_of_mem_sphere b.1.2] at hb'
              exact ha'.symm.trans (hEq.trans hb')
            · push Not at hpos
              have hhi : p.1.1 2 ≤ -7 / 16 := by
                by_contra hgt; push Not at hgt; exact hM ⟨hgt, by linarith⟩
              obtain ⟨U, hU, hU_inj⟩ := N.neck₂_loc_inj p (abs_le.mpr ⟨by linarith, by linarith⟩)
              have hopen2 : IsOpen {q : SphereS2 × ClosedD2 | -11 / 16 < q.1.1 2 ∧ q.1.1 2 < -5 / 16} :=
                (isOpen_Ioo (a := (-11 / 16 : ℝ)) (b := -5 / 16)).preimage hz_cont_S
              refine ⟨U ∩ {q | -11 / 16 < q.1.1 2 ∧ q.1.1 2 < -5 / 16},
                Filter.inter_mem hU (hopen2.mem_nhds ⟨by linarith, by linarith⟩), fun a ha b hb hEq => ?_⟩
              refine hU_inj ha.1 hb.1 ?_
              have ha' := N.extMapRaw_eq_neck2 (p := (a.1.1, a.2.1)) (hne_s a.1)
                (by rw [unitVec3_of_mem_sphere a.1.2]; exact ha.2.1)
                (by rw [unitVec3_of_mem_sphere a.1.2]; exact ha.2.2)
              have hb' := N.extMapRaw_eq_neck2 (p := (b.1.1, b.2.1)) (hne_s b.1)
                (by rw [unitVec3_of_mem_sphere b.1.2]; exact hb.2.1)
                (by rw [unitVec3_of_mem_sphere b.1.2]; exact hb.2.2)
              rw [unitVec3_of_mem_sphere a.1.2] at ha'
              rw [unitVec3_of_mem_sphere b.1.2] at hb'
              exact ha'.symm.trans (hEq.trans hb')
    extMap := N.extMapRaw
    contMDiffOn_extMap := hExt_md
    extMap_eq := fun _ _ => rfl }

/-- Exact core decomposition of `DoubleTubedAnnularNeckData.toAnnularCInfFramedSphere`. -/
theorem DoubleTubedAnnularNeckData.range_core_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂) :
    Set.range N.toAnnularCInfFramedSphere.core ⊆
      ((G.shiftFrame v₁ r₀ hr₀ hb₁).core '' {w : SphereS2 | -1 / 4 < w.1 2}) ∪
      (L.core '' {w : SphereS2 | |w.1 2| < 3 / 4}) ∪
      ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ.core '' {w : SphereS2 | w.1 2 < 1 / 4}) ∪
      (N.ψ₁ '' {x : Euc4 | ∃ w : SphereS2, |w.1 2 - 1 / 2| ≤ 1 / 8 ∧ x = neckModelMapZ (1 / 2) N.ε₁ (w.1, 0)}) ∪
      (N.ψ₂ '' {x : Euc4 | ∃ w : SphereS2, |w.1 2 + 1 / 2| ≤ 1 / 8 ∧ x = neckModelMapZ (-1 / 2) N.ε₂ (w.1, 0)}) := by
  rintro _ ⟨w, rfl⟩
  change N.extMapRaw (w.1, 0) ∈ _
  unfold DoubleTubedAnnularNeckData.extMapRaw; dsimp only
  rw [unitVec3_of_mem_sphere w.2]
  split_ifs with h1 h2 h3 h4
  · left; left; left; left
    let w' : SphereS2 := ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith)⟩
    refine ⟨w', ?_, ((G.shiftFrame v₁ r₀ hr₀ hb₁).extMap_eq w' ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩
    have hm := strictMono_doubleCapLatNorth h1
    rw [doubleCapLatNorth_of_le (by norm_num)] at hm
    change -1 / 4 < doubleCapLatNorth (w.1 2); linarith
  · left; right
    exact ⟨neckModelMapZ (1 / 2) N.ε₁ (w.1, 0), ⟨w, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
  · left; left; left; right
    let w' : SphereS2 := ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
    refine ⟨w', ?_, (L.extMap_eq w' ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩
    change |2 * w.1 2| < 3 / 4
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · right
    exact ⟨neckModelMapZ (-1 / 2) N.ε₂ (w.1, 0), ⟨w, abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
  · left; left; right
    let w' : SphereS2 := ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith)⟩
    refine ⟨w', ?_, ((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ.extMap_eq w' ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩
    have hm := strictMono_doubleCapLatNorth (show (5 / 8 : ℝ) < -w.1 2 by linarith)
    rw [doubleCapLatNorth_of_le (by norm_num)] at hm
    change -doubleCapLatNorth (-w.1 2) < 1 / 4; linarith

/-- Helper packaging `ContDiffAt ℝ ∞` + positive Jacobian + involution + hemisphere identities for `invStereo2_a5d` at `v ≠ 0`. -/
private lemma invStereo2_a5d_cd_props {v : Euc 2} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ invStereo2_a5d v ∧
    0 < LinearMap.det (fderiv ℝ invStereo2_a5d v).toLinearMap ∧
    invStereo2_a5d (invStereo2_a5d v) = v ∧
    sphereS2HemisphereMinusOriented (invStereo2_a5d v) = sphereS2HemispherePlus v ∧
    sphereS2HemispherePlus (invStereo2_a5d v) = sphereS2HemisphereMinusOriented v := by
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun h0 => hv (PiLp.ext fun i => by
    have h00 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h11 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    match i with | 0 => exact h00 | 1 => exact h11)
  have hp0 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0) v := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 1) v := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0 ^ 2 + x 1 ^ 2) v := (hp0.pow 2).add (hp1.pow 2)
  have hcd : ContDiffAt ℝ ∞ invStereo2_a5d v :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp v
      (contDiffAt_pi.mpr fun i => by fin_cases i; exact hp0.div hr hv_sq; exact hp1.neg.div hr hv_sq)
  have ⟨_, hdet, hinvol, h1, h2⟩ := invStereo2_a5d_props v hv_sq
  exact ⟨hcd, hdet, hinvol, h1, h2⟩

/-- Local orientation-preserving stereographic conjugate of ANY radial sphere map
`F(x,y,z) = (σ(z)x, σ(z)y, φ(z))` between `sphereLocalParam4D w₀` and `sphereLocalParam4D w₁`! -/
private lemma sphereRadialDiffeo_local_diffeo_a5d
    (φ σ : ℝ → ℝ) {a b : ℝ} (ha : -1 < a) (hb : b ≤ 1)
    (hφ_cd : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → ContDiffAt ℝ ∞ φ z)
    (hφ_deriv_pos : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → 0 < deriv φ z)
    (hφ_gt : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → -1 < φ z)
    (hσ_cd : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → ContDiffAt ℝ ∞ σ z)
    (hσ_pos : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → 0 < σ z)
    (hσ_sq : ∀ z, a < z → z < b ∨ (b = 1 ∧ z = 1) → σ z ^ 2 * (1 - z ^ 2) = 1 - φ z ^ 2)
    (hφ_cd_hi : b = 1 → ContDiffAt ℝ ∞ φ 1)
    (hσ_cd_hi : b = 1 → ContDiffAt ℝ ∞ σ 1)
    (w₀ : SphereS2) (hza : a < w₀.1 2) (hzb : w₀.1 2 < b ∨ (b = 1 ∧ w₀.1 2 = 1))
    (hw₁_mem : WithLp.toLp 2 ![σ (w₀.1 2) * w₀.1 0, σ (w₀.1 2) * w₀.1 1, φ (w₀.1 2)] ∈ SphereS2) :
    let F : Euc 3 → Euc 3 := fun w => WithLp.toLp 2 ![σ (w 2) * w 0, σ (w 2) * w 1, φ (w 2)]
    let w₁ : SphereS2 := ⟨F w₀.1, hw₁_mem⟩
    ∃ τ : Euc 2 → Euc 2,
      τ (sphereLocalCoord4D w₀) = sphereLocalCoord4D w₁ ∧
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) ∧
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap ∧
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀), F (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u)) := by
  intro F w₁
  let zOf : ℝ → ℝ := fun t => (1 - t) / (1 + t)
  let g : ℝ → ℝ := fun t => (1 + zOf t) * σ (zOf t) / (1 + φ (zOf t))
  let τ₀ : Euc 2 → Euc 2 := fun u => g (u 0 ^ 2 + u 1 ^ 2) • u
  have hmain := sphereRadialDiffeo_stereo_props_a5d φ σ ha hb hφ_cd hφ_deriv_pos hφ_gt
    hσ_cd hσ_pos hσ_sq hφ_cd_hi hσ_cd_hi
  have hplus_z : ∀ w : SphereS2, -1 < w.1 2 →
      let uP : Euc 2 := WithLp.toLp 2 ![w.1 0 / (1 + w.1 2), w.1 1 / (1 + w.1 2)]
      sphereS2HemispherePlus uP = w.1 := fun w hw => by
    intro uP
    have hd : 0 < 1 + w.1 2 := by linarith
    have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
    have hden : stereoDenom uP = 2 / (1 + w.1 2) := by
      unfold stereoDenom; simp only [uP, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hd.ne']; nlinarith
    refine PiLp.ext fun i => ?_
    match i with
    | 0 => change 2 * uP 0 / stereoDenom uP = w.1 0; rw [hden]; simp [uP]; field_simp [hd.ne']
    | 1 => change 2 * uP 1 / stereoDenom uP = w.1 1; rw [hden]; simp [uP]; field_simp [hd.ne']
    | 2 => change (1 - uP 0 ^ 2 - uP 1 ^ 2) / stereoDenom uP = w.1 2; rw [hden]; simp [uP]; field_simp [hd.ne']; nlinarith
  have hplus_inj : ∀ u : Euc 2, ∀ w : SphereS2, sphereS2HemispherePlus u = w.1 →
      u = WithLp.toLp 2 ![w.1 0 / (1 + w.1 2), w.1 1 / (1 + w.1 2)] := fun u w hw => by
    have hd : 0 < stereoDenom u := stereoDenom_pos u
    have h2 : w.1 2 = (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u := (congrArg (fun x : Euc 3 => x 2) hw).symm
    have h1w : 1 + w.1 2 = 2 / stereoDenom u := by
      rw [h2]; unfold stereoDenom; field_simp [hd.ne']; ring
    have h1w_ne : 1 + w.1 2 ≠ 0 := by rw [h1w]; positivity
    refine PiLp.ext fun i => ?_
    match i with
    | 0 =>
      have h0 : w.1 0 = 2 * u 0 / stereoDenom u := (congrArg (fun x : Euc 3 => x 0) hw).symm
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero]; rw [h0, h1w]; field_simp [hd.ne']
    | 1 =>
      have h1 : w.1 1 = 2 * u 1 / stereoDenom u := (congrArg (fun x : Euc 3 => x 1) hw).symm
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [h1, h1w]; field_simp [hd.ne']
  have hinv_to_minus : ∀ w : SphereS2, w.1 2 < 0 → -1 < w.1 2 →
      invStereo2_a5d (WithLp.toLp 2 ![w.1 0 / (1 + w.1 2), w.1 1 / (1 + w.1 2)]) = sphereLocalCoord4D w := fun w hlt hgt => by
    have hnot : ¬ (0 ≤ w.1 2) := not_le.mpr hlt
    have h1p : 0 < 1 + w.1 2 := by linarith
    have h1m : 0 < 1 - w.1 2 := by linarith
    have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 = (1 - w.1 2) * (1 + w.1 2) := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; nlinarith
    have hsum : (w.1 0 / (1 + w.1 2)) ^ 2 + (w.1 1 / (1 + w.1 2)) ^ 2 = (1 - w.1 2) / (1 + w.1 2) := by
      field_simp [h1p.ne']; linarith
    have hsum_ne : (1 - w.1 2) / (1 + w.1 2) ≠ 0 := (div_pos h1m h1p).ne'
    refine PiLp.ext fun i => ?_
    match i with
    | 0 =>
      simp only [invStereo2_a5d, sphereLocalCoord4D, hnot, ↓reduceIte, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hsum]; field_simp [h1p.ne', h1m.ne']
    | 1 =>
      simp only [invStereo2_a5d, sphereLocalCoord4D, hnot, ↓reduceIte, WithLp.ofLp_toLp,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hsum]; field_simp [h1p.ne', h1m.ne']
  -- Lift `uP₀` (stereographic-plus coordinate of `w₀`) to `τ₀ uP₀` (stereographic-plus coordinate of `w₁`)!
  let uP₀ : Euc 2 := WithLp.toLp 2 ![w₀.1 0 / (1 + w₀.1 2), w₀.1 1 / (1 + w₀.1 2)]
  have huP₀_eq : sphereS2HemispherePlus uP₀ = w₀.1 := hplus_z w₀ (by linarith)
  have huP₀_z : (sphereS2HemispherePlus uP₀) 2 = w₀.1 2 := congrArg (fun x : Euc 3 => x 2) huP₀_eq
  obtain ⟨hτ₀_conj, hτ₀_cd, hτ₀_det⟩ := hmain uP₀ (huP₀_z ▸ hza) (huP₀_z ▸ hzb)
  have hτ₀_val : τ₀ uP₀ = WithLp.toLp 2 ![w₁.1 0 / (1 + w₁.1 2), w₁.1 1 / (1 + w₁.1 2)] :=
    hplus_inj (τ₀ uP₀) w₁ (hτ₀_conj.trans (congrArg F huP₀_eq))
  have hτ₀_ev : ∀ᶠ u in 𝓝 uP₀, sphereS2HemispherePlus (τ₀ u) = F (sphereS2HemispherePlus u) := by
    have hz_open : IsOpen {u : Euc 2 | a < (sphereS2HemispherePlus u) 2} :=
      isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp contDiff_sphereS2HemispherePlus.continuous)
    have hmem : ∀ᶠ u in 𝓝 uP₀, a < (sphereS2HemispherePlus u) 2 ∧
        ((sphereS2HemispherePlus u) 2 < b ∨ (b = 1 ∧ (sphereS2HemispherePlus u) 2 = 1)) := by
      rcases hzb with hlt | ⟨hb1, hz1⟩
      · have hopen : IsOpen {u : Euc 2 | a < (sphereS2HemispherePlus u) 2 ∧ (sphereS2HemispherePlus u) 2 < b} :=
          (isOpen_Ioo (a := a) (b := b)).preimage
            ((PiLp.continuous_apply 2 _ 2).comp contDiff_sphereS2HemispherePlus.continuous)
        filter_upwards [hopen.mem_nhds ⟨huP₀_z ▸ hza, huP₀_z ▸ hlt⟩] with u hu
        exact ⟨hu.1, Or.inl hu.2⟩
      · filter_upwards [hz_open.mem_nhds (show a < (sphereS2HemispherePlus uP₀) 2 by rw [huP₀_z]; exact hza)] with u hu
        refine ⟨hu, ?_⟩
        have hle1 : (sphereS2HemispherePlus u) 2 ≤ 1 := by
          have h := sphereS2HemispherePlus_mem_sphere u
          exact (abs_le.mp (by simpa [Real.norm_eq_abs] using
            (PiLp.norm_apply_le _ (2 : Fin 3)).trans (mem_sphere_zero_iff_norm.mp h).le)).2
        rcases eq_or_lt_of_le hle1 with heq | hlt
        · exact Or.inr ⟨hb1, heq⟩
        · exact Or.inl (hb1 ▸ hlt)
    filter_upwards [hmem] with u ⟨h1, h2⟩
    exact (hmain u h1 h2).1
  -- Helper: compose `f` with `invStereo2_a5d` on the left when `w₁.1 2 < 0`
  have hstepR : ∀ (f : Euc 2 → Euc 2) (a₀ : Euc 2),
      f a₀ = uP₀ → ContDiffAt ℝ ∞ f a₀ → 0 < LinearMap.det (fderiv ℝ f a₀).toLinearMap →
      (∀ᶠ u in 𝓝 a₀, sphereS2HemispherePlus (f u) = sphereLocalParam4D w₀ u) →
      ∃ τ : Euc 2 → Euc 2,
        τ a₀ = sphereLocalCoord4D w₁ ∧ ContDiffAt ℝ ∞ τ a₀ ∧
        0 < LinearMap.det (fderiv ℝ τ a₀).toLinearMap ∧
        (∀ᶠ u in 𝓝 a₀, F (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u)) := by
    intro f a₀ hfa₀ hf_cd hf_det hf_ev
    have hcomp_cd : ContDiffAt ℝ ∞ (τ₀ ∘ f) a₀ := (hfa₀.symm ▸ hτ₀_cd).comp a₀ hf_cd
    have hcomp_det : 0 < LinearMap.det (fderiv ℝ (τ₀ ∘ f) a₀).toLinearMap := by
      have hfd := ((hfa₀.symm ▸ hτ₀_cd).differentiableAt (by simp)).hasFDerivAt.comp a₀
        (hf_cd.differentiableAt (by simp)).hasFDerivAt
      rw [hfd.fderiv]
      change 0 < LinearMap.det ((fderiv ℝ τ₀ (f a₀)).toLinearMap.comp (fderiv ℝ f a₀).toLinearMap)
      rw [LinearMap.det_comp, hfa₀]
      exact mul_pos hτ₀_det hf_det
    have hcomp_ev : ∀ᶠ u in 𝓝 a₀, F (sphereLocalParam4D w₀ u) = sphereS2HemispherePlus ((τ₀ ∘ f) u) := by
      have h1 : ∀ᶠ u in 𝓝 a₀, sphereS2HemispherePlus (τ₀ (f u)) = F (sphereS2HemispherePlus (f u)) :=
        (hf_cd.continuousAt.tendsto.mono_right (by rw [hfa₀])).eventually hτ₀_ev
      filter_upwards [hf_ev, h1] with u hu1 hu2
      rw [← hu1, ← hu2]; rfl
    by_cases hw1 : 0 ≤ w₁.1 2
    · refine ⟨τ₀ ∘ f, ?_, hcomp_cd, hcomp_det, ?_⟩
      · change τ₀ (f a₀) = sphereLocalCoord4D w₁
        rw [hfa₀, hτ₀_val]; simp [sphereLocalCoord4D, hw1]
      · filter_upwards [hcomp_ev] with u hu
        rw [hu]; simp [sphereLocalParam4D, hw1]
    · push Not at hw1
      have hw1_gt : -1 < w₁.1 2 := hφ_gt (w₀.1 2) hza hzb
      have hτ_ne : τ₀ (f a₀) ≠ 0 := by
        rw [hfa₀, hτ₀_val]; intro h0
        have h1 := congrArg (fun v : Euc 2 => v 0) h0
        have h2 := congrArg (fun v : Euc 2 => v 1) h0
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h1 h2
        have hd : 0 < 1 + w₁.1 2 := by linarith
        have hw10 : w₁.1 0 = 0 := (div_eq_zero_iff.mp h1).resolve_right hd.ne'
        have hw11 : w₁.1 1 = 0 := (div_eq_zero_iff.mp h2).resolve_right hd.ne'
        have hsq := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w₁.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
        simp only [Real.norm_eq_abs, sq_abs, one_pow, hw10, hw11] at hsq; nlinarith
      obtain ⟨hinv_cd, hinv_det, _, hinv_eq, _⟩ := invStereo2_a5d_cd_props hτ_ne
      refine ⟨invStereo2_a5d ∘ (τ₀ ∘ f), ?_, hinv_cd.comp a₀ hcomp_cd, ?_, ?_⟩
      · change invStereo2_a5d (τ₀ (f a₀)) = sphereLocalCoord4D w₁
        rw [hfa₀, hτ₀_val]; exact hinv_to_minus w₁ hw1 hw1_gt
      · have hfd := (hinv_cd.differentiableAt (by simp)).hasFDerivAt.comp a₀
          (hcomp_cd.differentiableAt (by simp)).hasFDerivAt
        rw [hfd.fderiv]
        change 0 < LinearMap.det ((fderiv ℝ invStereo2_a5d ((τ₀ ∘ f) a₀)).toLinearMap.comp
          (fderiv ℝ (τ₀ ∘ f) a₀).toLinearMap)
        rw [LinearMap.det_comp]; exact mul_pos hinv_det hcomp_det
      · have hne_ev : ∀ᶠ u in 𝓝 a₀, (τ₀ ∘ f) u ≠ 0 :=
          hcomp_cd.continuousAt.eventually (isOpen_ne.mem_nhds hτ_ne)
        filter_upwards [hcomp_ev, hne_ev] with u hu hne
        have ⟨_, _, _, hsu, _⟩ := invStereo2_a5d_cd_props hne
        rw [hu, ← hsu]; simp [sphereLocalParam4D, not_le.mpr hw1]
  -- Choose `f = id` if `0 ≤ w₀.1 2`, else `f = invStereo2_a5d`!
  by_cases hw0 : 0 ≤ w₀.1 2
  · refine hstepR id (sphereLocalCoord4D w₀) ?_ contDiffAt_id ?_ ?_
    · simp [sphereLocalCoord4D, hw0, uP₀]
    · rw [fderiv_id]; simp
    · exact Filter.Eventually.of_forall fun u => by simp [sphereLocalParam4D, hw0]
  · push Not at hw0
    have hw0_gt : -1 < w₀.1 2 := by linarith
    have ha0_ne : sphereLocalCoord4D w₀ ≠ 0 := by
      rw [← hinv_to_minus w₀ hw0 hw0_gt]; intro h0
      have huP_ne : uP₀ ≠ 0 := by
        intro hu0
        have h1 := congrArg (fun v : Euc 2 => v 0) hu0
        have h2 := congrArg (fun v : Euc 2 => v 1) hu0
        simp only [uP₀, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h1 h2
        have hd : 0 < 1 + w₀.1 2 := by linarith
        have hw00 : w₀.1 0 = 0 := (div_eq_zero_iff.mp h1).resolve_right hd.ne'
        have hw01 : w₀.1 1 = 0 := (div_eq_zero_iff.mp h2).resolve_right hd.ne'
        have hsq := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w₀.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
        simp only [Real.norm_eq_abs, sq_abs, one_pow, hw00, hw01] at hsq; nlinarith
      have ⟨_, _, hinvol, _, _⟩ := invStereo2_a5d_cd_props huP_ne
      have h0' : invStereo2_a5d uP₀ = 0 := h0
      have h1 : invStereo2_a5d (0 : Euc 2) = 0 := by
        ext i; match i with | 0 => simp [invStereo2_a5d] | 1 => simp [invStereo2_a5d]
      rw [h0', h1] at hinvol; exact huP_ne hinvol.symm
    obtain ⟨hinv_cd, hinv_det, _, _, _⟩ := invStereo2_a5d_cd_props ha0_ne
    have hfa0 : invStereo2_a5d (sphereLocalCoord4D w₀) = uP₀ := by
      have huP_ne : uP₀ ≠ 0 := by
        intro hu0
        have h1 := congrArg (fun v : Euc 2 => v 0) hu0
        have h2 := congrArg (fun v : Euc 2 => v 1) hu0
        simp only [uP₀, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h1 h2
        have hd : 0 < 1 + w₀.1 2 := by linarith
        have hw00 : w₀.1 0 = 0 := (div_eq_zero_iff.mp h1).resolve_right hd.ne'
        have hw01 : w₀.1 1 = 0 := (div_eq_zero_iff.mp h2).resolve_right hd.ne'
        have hsq := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w₀.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
        simp only [Real.norm_eq_abs, sq_abs, one_pow, hw00, hw01] at hsq; nlinarith
      rw [← hinv_to_minus w₀ hw0 hw0_gt]
      exact (invStereo2_a5d_cd_props huP_ne).2.2.1
    refine hstepR invStereo2_a5d (sphereLocalCoord4D w₀) hfa0 hinv_cd hinv_det ?_
    filter_upwards [isOpen_ne.mem_nhds ha0_ne] with u hu
    have ⟨_, _, _, _, hsu⟩ := invStereo2_a5d_cd_props hu
    rw [hsu]; simp [sphereLocalParam4D, not_le.mpr hw0]

/-- Local orientation-preserving stereographic conjugate of `doubleCapNorth` on `w₀.1 2 > 9/16`. -/
private lemma doubleCapNorth_local_diffeo_a5d (w₀ : SphereS2) (hw₀ : 9 / 16 < w₀.1 2) :
    let w₁ : SphereS2 := ⟨doubleCapNorth w₀.1, doubleCapNorth_mem_sphere hw₀⟩
    ∃ τ : Euc 2 → Euc 2,
      τ (sphereLocalCoord4D w₀) = sphereLocalCoord4D w₁ ∧
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) ∧
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap ∧
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀),
        doubleCapNorth (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u)) := by
  have hle1 : w₀.1 2 ≤ 1 := (abs_le.mp (by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w₀.1 (2 : Fin 3)).trans
      (mem_sphere_zero_iff_norm.mp w₀.2).le)).2
  have hzb : w₀.1 2 < 1 ∨ (1 = (1 : ℝ) ∧ w₀.1 2 = 1) := by
    rcases eq_or_lt_of_le hle1 with h | h
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl h
  exact sphereRadialDiffeo_local_diffeo_a5d doubleCapLatNorth doubleCapScaleNorth
    (a := 9 / 16) (b := 1) (by norm_num) le_rfl
    (fun _ _ _ => contDiff_doubleCapLatNorth.contDiffAt)
    (fun z _ _ => by linarith [deriv_doubleCapLatNorth_ge_two z])
    (fun z hz _ => by
      have h := strictMono_doubleCapLatNorth hz
      rw [doubleCapLatNorth_of_le (by norm_num)] at h; linarith)
    (fun z hz _ => contDiffAt_doubleCapScaleNorth hz)
    (fun z hz _ => doubleCapScaleNorth_pos hz)
    (fun z hz hz1 => doubleCapScaleNorth_sq hz (by rcases hz1 with h | ⟨_, h⟩ <;> linarith))
    (fun _ => contDiff_doubleCapLatNorth.contDiffAt)
    (fun _ => contDiffAt_doubleCapScaleNorth (by norm_num))
    w₀ hw₀ hzb (doubleCapNorth_mem_sphere hw₀)

/-- Local orientation-preserving stereographic conjugate of `doubleBeltMid` on `|w₀.1 2| < 7/16`. -/
private lemma doubleBeltMid_local_diffeo_a5d (w₀ : SphereS2) (hw₀ : |w₀.1 2| < 7 / 16) :
    let w₁ : SphereS2 := ⟨doubleBeltMid w₀.1, doubleBeltMid_mem_sphere hw₀⟩
    ∃ τ : Euc 2 → Euc 2,
      τ (sphereLocalCoord4D w₀) = sphereLocalCoord4D w₁ ∧
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) ∧
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap ∧
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀),
        doubleBeltMid (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u)) := by
  have hab := abs_lt.mp hw₀
  exact sphereRadialDiffeo_local_diffeo_a5d (fun z => 2 * z) doubleBeltScale
    (a := -7 / 16) (b := 7 / 16) (by norm_num) (by norm_num)
    (fun _ _ _ => contDiffAt_const.mul contDiffAt_id)
    (fun z _ _ => by
      have h : HasDerivAt (fun t : ℝ => 2 * t) 2 z := by simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
      rw [h.deriv]; norm_num)
    (fun z hz _ => by linarith)
    (fun z hz1 hz2 => contDiffAt_doubleBeltScale (abs_lt.mpr ⟨by linarith, by rcases hz2 with h | ⟨h, _⟩; exact h; norm_num at h⟩))
    (fun z hz1 hz2 => doubleBeltScale_pos (abs_lt.mpr ⟨by linarith, by rcases hz2 with h | ⟨h, _⟩; exact h; norm_num at h⟩))
    (fun z hz1 hz2 => doubleBeltScale_sq (abs_lt.mpr ⟨by linarith, by rcases hz2 with h | ⟨h, _⟩; exact h; norm_num at h⟩))
    (fun h => by norm_num at h)
    (fun h => by norm_num at h)
    w₀ (by linarith [hab.1]) (Or.inl hab.2) (doubleBeltMid_mem_sphere hw₀)

/-- Local orientation-preserving stereographic conjugate of `doubleCapSouth` on `w₀.1 2 < -9/16`. -/
private lemma doubleCapSouth_local_diffeo_a5d (w₀ : SphereS2) (hw₀ : w₀.1 2 < -9 / 16) :
    let w₁ : SphereS2 := ⟨doubleCapSouth w₀.1, doubleCapSouth_mem_sphere hw₀⟩
    ∃ τ : Euc 2 → Euc 2,
      τ (sphereLocalCoord4D w₀) = sphereLocalCoord4D w₁ ∧
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) ∧
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap ∧
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀),
        doubleCapSouth (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u)) := by
  intro w₁
  let w₀r : SphereS2 := reflectZSphereS2 w₀
  have hw₀r : 9 / 16 < w₀r.1 2 := by change 9 / 16 < -w₀.1 2; linarith
  let w₁r : SphereS2 := ⟨doubleCapNorth w₀r.1, doubleCapNorth_mem_sphere hw₀r⟩
  have hw₁_eq : w₁ = reflectZSphereS2 w₁r := Subtype.ext rfl
  obtain ⟨τN, hτN_pt, hτN_cd, hτN_det, hτN_ev⟩ := doubleCapNorth_local_diffeo_a5d w₀r hw₀r
  have hcoord0 : sphereLocalCoord4D w₀r = reflectX1Euc2_a5d (sphereLocalCoord4D w₀) := by
    have hnot : ¬ (0 ≤ w₀.1 2) := by linarith
    have hpos : 0 ≤ w₀r.1 2 := by linarith
    have hpos' : 0 ≤ -(w₀.1 2) := hpos
    refine PiLp.ext fun i => ?_
    match i with
    | 0 => simp [sphereLocalCoord4D, w₀r, reflectZSphereS2, reflectZEuc3CLE, reflectX1Euc2_a5d, hnot, hpos']; ring
    | 1 => simp [sphereLocalCoord4D, w₀r, reflectZSphereS2, reflectZEuc3CLE, reflectX1Euc2_a5d, hnot, hpos']; ring
  have hparam0 : ∀ u : Euc 2, reflectZEuc3CLE (sphereLocalParam4D w₀ u) =
      sphereLocalParam4D w₀r (reflectX1Euc2_a5d u) := fun u => by
    have hnot : ¬ (0 ≤ w₀.1 2) := by linarith
    have hpos : 0 ≤ w₀r.1 2 := by linarith
    simp only [sphereLocalParam4D, hnot, hpos, ↓reduceIte, sphereS2HemisphereMinusOriented,
      sphereS2HemisphereMinus, sphereS2HemispherePlus]
    have hrx : WithLp.toLp 2 ![u 0, -u 1] = reflectX1Euc2_a5d u := by
      refine PiLp.ext fun i => ?_; match i with | 0 => rfl | 1 => rfl
    rw [hrx]
    refine PiLp.ext fun i => ?_
    match i with
    | 0 => simp [reflectZEuc3CLE, reflectX1Euc2_a5d]
    | 1 => simp [reflectZEuc3CLE, reflectX1Euc2_a5d]
    | 2 => simp [reflectZEuc3CLE, reflectX1Euc2_a5d, stereoDenom]; ring
  have hparam1_neg : ∀ v : Euc 2, reflectZEuc3CLE (sphereS2HemispherePlus v) =
      sphereS2HemisphereMinusOriented (reflectX1Euc2_a5d v) := fun v => by
    have hrx : WithLp.toLp 2 ![reflectX1Euc2_a5d v 0, -reflectX1Euc2_a5d v 1] = v := by
      refine PiLp.ext fun i => ?_
      match i with | 0 => simp [reflectX1Euc2_a5d] | 1 => simp [reflectX1Euc2_a5d]
    simp only [sphereS2HemisphereMinusOriented, hrx, sphereS2HemisphereMinus, sphereS2HemispherePlus]
    refine PiLp.ext fun i => ?_
    match i with
    | 0 => simp [reflectZEuc3CLE, reflectX1Euc2_a5d]
    | 1 => simp [reflectZEuc3CLE, reflectX1Euc2_a5d]
    | 2 => simp [reflectZEuc3CLE, reflectX1Euc2_a5d, stereoDenom]; ring
  have hdet_rx : LinearMap.det reflectX1Euc2_a5d.toLinearMap = -1 := by
    let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B2, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix B2 B2 reflectX1Euc2_a5d.toLinearMap 0 0 = 1 := by
      simp [LinearMap.toMatrix_apply, B2, reflectX1Euc2_a5d, EuclideanSpace.basisFun_apply]
    have h01 : LinearMap.toMatrix B2 B2 reflectX1Euc2_a5d.toLinearMap 0 1 = 0 := by
      simp [LinearMap.toMatrix_apply, B2, reflectX1Euc2_a5d, EuclideanSpace.basisFun_apply]
    have h10 : LinearMap.toMatrix B2 B2 reflectX1Euc2_a5d.toLinearMap 1 0 = 0 := by
      simp [LinearMap.toMatrix_apply, B2, reflectX1Euc2_a5d, EuclideanSpace.basisFun_apply]
    have h11 : LinearMap.toMatrix B2 B2 reflectX1Euc2_a5d.toLinearMap 1 1 = -1 := by
      simp [LinearMap.toMatrix_apply, B2, reflectX1Euc2_a5d, EuclideanSpace.basisFun_apply]
    rw [h00, h01, h10, h11]; norm_num
  by_cases hz0 : w₁r.1 2 = 0
  · have hw1_z : w₁.1 2 = 0 := by change -w₁r.1 2 = 0; rw [hz0, neg_zero]
    have hpos1r : 0 ≤ w₁r.1 2 := by linarith
    have hpos1 : 0 ≤ w₁.1 2 := by linarith
    have hτN_ne : τN (sphereLocalCoord4D w₀r) ≠ 0 := by
      rw [hτN_pt]; intro h0
      change sphereLocalCoord4D w₁r = 0 at h0
      have h1 := congrArg (fun v : Euc 2 => v 0) h0
      have h2 := congrArg (fun v : Euc 2 => v 1) h0
      simp only [sphereLocalCoord4D, hpos1r, ↓reduceIte, PiLp.zero_apply] at h1 h2
      simp only [hz0, add_zero, div_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have hsq := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w₁r.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
      simp only [Real.norm_eq_abs, sq_abs, one_pow, h1, h2, hz0] at hsq; norm_num at hsq
    have hrx_ne : reflectX1Euc2_a5d (τN (sphereLocalCoord4D w₀r)) ≠ 0 := fun h0 =>
      hτN_ne (reflectX1Euc2_a5d.injective (h0.trans (map_zero reflectX1Euc2_a5d).symm))
    let τ : Euc 2 → Euc 2 := fun u => invStereo2_a5d (reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u)))
    obtain ⟨hinv_cd, hinv_det, _, _, _⟩ := invStereo2_a5d_cd_props hrx_ne
    have hinv_cd' : ContDiffAt ℝ ∞ invStereo2_a5d (reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d (sphereLocalCoord4D w₀)))) := by
      rwa [← hcoord0]
    have hmid_cd : ContDiffAt ℝ ∞ (fun u => reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u))) (sphereLocalCoord4D w₀) :=
      reflectX1Euc2_a5d.contDiff.contDiffAt.comp (sphereLocalCoord4D w₀)
        ((hcoord0 ▸ hτN_cd).comp (sphereLocalCoord4D w₀) reflectX1Euc2_a5d.contDiff.contDiffAt)
    have hmid_det : 0 < LinearMap.det (fderiv ℝ (fun u => reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u)))
        (sphereLocalCoord4D w₀)).toLinearMap := by
      have hfd1 := ((hcoord0 ▸ hτN_cd).differentiableAt (by simp)).hasFDerivAt.comp (sphereLocalCoord4D w₀)
        reflectX1Euc2_a5d.hasFDerivAt
      have hfd2 := reflectX1Euc2_a5d.hasFDerivAt.comp (sphereLocalCoord4D w₀) hfd1
      have hfd2_eq : fderiv ℝ (fun u => reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u))) (sphereLocalCoord4D w₀) =
          reflectX1Euc2_a5d.toContinuousLinearMap.comp
            ((fderiv ℝ τN (reflectX1Euc2_a5d (sphereLocalCoord4D w₀))).comp reflectX1Euc2_a5d.toContinuousLinearMap) :=
        hfd2.fderiv
      rw [hfd2_eq]
      change 0 < LinearMap.det (reflectX1Euc2_a5d.toLinearMap.comp
        ((fderiv ℝ τN (reflectX1Euc2_a5d (sphereLocalCoord4D w₀))).toLinearMap.comp reflectX1Euc2_a5d.toLinearMap))
      rw [LinearMap.det_comp, LinearMap.det_comp, hdet_rx, ← hcoord0]; linarith
    refine ⟨τ, ?_, show ContDiffAt ℝ ∞ (invStereo2_a5d ∘ fun u => reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u)))
      (sphereLocalCoord4D w₀) from hinv_cd'.comp (sphereLocalCoord4D w₀) hmid_cd, ?_, ?_⟩
    · change invStereo2_a5d (reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d (sphereLocalCoord4D w₀)))) = sphereLocalCoord4D w₁
      rw [← hcoord0, hτN_pt]
      have hsq : w₁r.1 0 ^ 2 + w₁r.1 1 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w₁r.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs, one_pow, hz0] at h; linarith
      refine PiLp.ext fun i => ?_
      match i with
      | 0 =>
        have h0 : reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) 0 = w₁r.1 0 := by
          simp [reflectX1Euc2_a5d, sphereLocalCoord4D, hpos1r, hz0]
        have h1 : reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) 1 = -w₁r.1 1 := by
          simp [reflectX1Euc2_a5d, sphereLocalCoord4D, hpos1r, hz0]
        change reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) 0 /
            (reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) 0 ^ 2 + reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) 1 ^ 2) =
          (sphereLocalCoord4D w₁) 0
        rw [h0, h1, neg_sq, hsq, div_one]
        simp only [sphereLocalCoord4D, hpos1, ↓reduceIte]
        simp only [hw1_z, add_zero, div_one, Matrix.cons_val_zero]
        rfl
      | 1 =>
        have h0 : reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) 0 = w₁r.1 0 := by
          simp [reflectX1Euc2_a5d, sphereLocalCoord4D, hpos1r, hz0]
        have h1 : reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) 1 = -w₁r.1 1 := by
          simp [reflectX1Euc2_a5d, sphereLocalCoord4D, hpos1r, hz0]
        change -reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) 1 /
            (reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) 0 ^ 2 + reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) 1 ^ 2) =
          (sphereLocalCoord4D w₁) 1
        rw [h0, h1, neg_sq, neg_neg, hsq, div_one]
        simp only [sphereLocalCoord4D, hpos1, ↓reduceIte]
        simp only [hw1_z, add_zero, div_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rfl
    · have hfd := (hinv_cd'.differentiableAt (by simp)).hasFDerivAt.comp
        (sphereLocalCoord4D w₀) (hmid_cd.differentiableAt (by simp)).hasFDerivAt
      have hfd_eq : fderiv ℝ τ (sphereLocalCoord4D w₀) =
          (fderiv ℝ invStereo2_a5d (reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d (sphereLocalCoord4D w₀))))).comp
            (fderiv ℝ (fun u => reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u))) (sphereLocalCoord4D w₀)) :=
        hfd.fderiv
      rw [hfd_eq]
      change 0 < LinearMap.det ((fderiv ℝ invStereo2_a5d _).toLinearMap.comp (fderiv ℝ _ _).toLinearMap)
      rw [LinearMap.det_comp, ← hcoord0]; exact mul_pos hinv_det hmid_det
    · have hev1 : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀),
          doubleCapNorth (sphereLocalParam4D w₀r (reflectX1Euc2_a5d u)) =
            sphereLocalParam4D w₁r (τN (reflectX1Euc2_a5d u)) :=
        (reflectX1Euc2_a5d.continuous.continuousAt.tendsto.mono_right (by rw [← hcoord0])).eventually hτN_ev
      have hev2 : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀), reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u)) ≠ 0 :=
        hmid_cd.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa [hcoord0] using hrx_ne))
      filter_upwards [hev1, hev2] with u hu1 hu2
      change reflectZEuc3CLE (doubleCapNorth (reflectZEuc3CLE (sphereLocalParam4D w₀ u))) =
        sphereLocalParam4D w₁ (invStereo2_a5d (reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u))))
      rw [hparam0 u, hu1]
      simp only [sphereLocalParam4D, hpos1r, hpos1, ↓reduceIte]
      rw [hparam1_neg]
      exact (invStereo2_a5d_cd_props hu2).2.2.2.2.symm
  · let τ : Euc 2 → Euc 2 := fun u => reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u))
    have hτ_cd : ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) :=
      reflectX1Euc2_a5d.contDiff.contDiffAt.comp (sphereLocalCoord4D w₀)
        ((hcoord0 ▸ hτN_cd).comp (sphereLocalCoord4D w₀) reflectX1Euc2_a5d.contDiff.contDiffAt)
    have hτ_det : 0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap := by
      have hfd1 := ((hcoord0 ▸ hτN_cd).differentiableAt (by simp)).hasFDerivAt.comp (sphereLocalCoord4D w₀)
        reflectX1Euc2_a5d.hasFDerivAt
      have hfd2 := reflectX1Euc2_a5d.hasFDerivAt.comp (sphereLocalCoord4D w₀) hfd1
      have hfd2_eq : fderiv ℝ τ (sphereLocalCoord4D w₀) =
          reflectX1Euc2_a5d.toContinuousLinearMap.comp
            ((fderiv ℝ τN (reflectX1Euc2_a5d (sphereLocalCoord4D w₀))).comp reflectX1Euc2_a5d.toContinuousLinearMap) :=
        hfd2.fderiv
      rw [hfd2_eq]
      change 0 < LinearMap.det (reflectX1Euc2_a5d.toLinearMap.comp
        ((fderiv ℝ τN (reflectX1Euc2_a5d (sphereLocalCoord4D w₀))).toLinearMap.comp reflectX1Euc2_a5d.toLinearMap))
      rw [LinearMap.det_comp, LinearMap.det_comp, hdet_rx, ← hcoord0]; linarith
    have hev1 : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀),
        doubleCapNorth (sphereLocalParam4D w₀r (reflectX1Euc2_a5d u)) =
          sphereLocalParam4D w₁r (τN (reflectX1Euc2_a5d u)) :=
      (reflectX1Euc2_a5d.continuous.continuousAt.tendsto.mono_right (by rw [← hcoord0])).eventually hτN_ev
    refine ⟨τ, ?_, hτ_cd, hτ_det, ?_⟩
    · change reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d (sphereLocalCoord4D w₀))) = sphereLocalCoord4D w₁
      rw [← hcoord0, hτN_pt]
      change reflectX1Euc2_a5d (sphereLocalCoord4D w₁r) = sphereLocalCoord4D w₁
      have hw1_0 : w₁.1 0 = w₁r.1 0 := rfl
      have hw1_1 : w₁.1 1 = w₁r.1 1 := rfl
      have hw1_2 : w₁.1 2 = -w₁r.1 2 := rfl
      have hrx0 : ∀ v : Euc 2, reflectX1Euc2_a5d v 0 = v 0 := fun _ => rfl
      have hrx1 : ∀ v : Euc 2, reflectX1Euc2_a5d v 1 = -v 1 := fun _ => rfl
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · have hnot : ¬ (0 ≤ w₁r.1 2) := not_le.mpr hlt
        have hpos : 0 ≤ w₁.1 2 := by rw [hw1_2]; linarith
        refine PiLp.ext fun i => ?_
        match i with
        | 0 => rw [hrx0]; simp only [sphereLocalCoord4D, hnot, hpos, ↓reduceIte, Matrix.cons_val_zero]; rw [hw1_0, hw1_2]; ring
        | 1 => rw [hrx1]; simp only [sphereLocalCoord4D, hnot, hpos, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hw1_1, hw1_2]; ring
      · have hpos : 0 ≤ w₁r.1 2 := hgt.le
        have hnot : ¬ (0 ≤ w₁.1 2) := by rw [hw1_2]; linarith
        refine PiLp.ext fun i => ?_
        match i with
        | 0 => rw [hrx0]; simp only [sphereLocalCoord4D, hnot, hpos, ↓reduceIte, Matrix.cons_val_zero]; rw [hw1_0, hw1_2]; ring
        | 1 => rw [hrx1]; simp only [sphereLocalCoord4D, hnot, hpos, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hw1_1, hw1_2]; ring
    · filter_upwards [hev1] with u hu
      change reflectZEuc3CLE (doubleCapNorth (reflectZEuc3CLE (sphereLocalParam4D w₀ u))) =
        sphereLocalParam4D w₁ (reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u)))
      rw [hparam0 u, hu]
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · have hnot : ¬ (0 ≤ w₁r.1 2) := not_le.mpr hlt
        have hpos : 0 ≤ w₁.1 2 := by change 0 ≤ -w₁r.1 2; linarith
        simp only [sphereLocalParam4D, hnot, hpos, ↓reduceIte]
        have h1 := hparam1_neg (reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u)))
        have h2 : reflectX1Euc2_a5d (reflectX1Euc2_a5d (τN (reflectX1Euc2_a5d u))) = τN (reflectX1Euc2_a5d u) := by
          refine PiLp.ext fun i => ?_; match i with | 0 => simp [reflectX1Euc2_a5d] | 1 => simp [reflectX1Euc2_a5d]
        rw [h2] at h1
        have h3 := congrArg reflectZEuc3CLE h1
        have h4 : ∀ x : Euc 3, reflectZEuc3CLE (reflectZEuc3CLE x) = x := fun x => by
          refine PiLp.ext fun i => ?_
          match i with | 0 => simp [reflectZEuc3CLE] | 1 => simp [reflectZEuc3CLE] | 2 => simp [reflectZEuc3CLE]
        rw [h4] at h3; exact h3.symm
      · have hpos : 0 ≤ w₁r.1 2 := hgt.le
        have hnot : ¬ (0 ≤ w₁.1 2) := by change ¬ (0 ≤ -w₁r.1 2); linarith
        simp only [sphereLocalParam4D, hnot, hpos, ↓reduceIte]
        exact hparam1_neg (τN (reflectX1Euc2_a5d u))

private def euc4ToEuc2ProdCLE_a5d : Euc4 ≃L[ℝ] Euc 2 × Euc 2 :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun a b => Prod.ext (PiLp.ext fun i => by fin_cases i <;> rfl)
       (PiLp.ext fun i => by fin_cases i <;> rfl)
     map_smul' := fun c a => Prod.ext (PiLp.ext fun i => by fin_cases i <;> rfl)
       (PiLp.ext fun i => by fin_cases i <;> rfl) } : Euc4 ≃ₗ[ℝ] Euc 2 × Euc 2).toContinuousLinearEquiv

private lemma bijective_of_det_ne_zero_euc2_a5d (A : Euc 2 →L[ℝ] Euc 2)
    (hdet : LinearMap.det A.toLinearMap ≠ 0) : Function.Bijective A := by
  have hinj : Function.Injective A := by
    refine (LinearMap.ker_eq_bot (f := A.toLinearMap)).mp ?_
    by_contra hne
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hAv : A v = 0 := hv_ker
    let B2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hM := LinearMap.det_toMatrix B2 A.toLinearMap
    let M := LinearMap.toMatrix B2 B2 A.toLinearMap
    have hmul : Matrix.mulVec M (fun i => v i) = 0 := by
      ext i
      have h1 : (M.mulVec (B2.repr v)) i = (B2.repr (A v)) i := by
        rw [LinearMap.toMatrix_mulVec_repr]; rfl
      have h2 : B2.repr v = fun j => v j := by ext j; simp [B2]
      rw [← h2, h1, hAv]; simp
    have hdetM : M.det = 0 := by
      by_contra hd
      have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd)
      rcases hunit with ⟨U, hU⟩
      have h0 : (fun i => v i) = 0 := by
        calc (fun i => v i) = (U.inv * M).mulVec (fun i => v i) := by rw [← hU, U.inv_val, Matrix.one_mulVec]
          _ = U.inv.mulVec (M.mulVec (fun i => v i)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hmul, Matrix.mulVec_zero]
      exact hv_ne (PiLp.ext fun i => congrFun h0 i)
    exact hdet (hM.symm.trans hdetM)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Full 4D Framing Bijectivity of `DoubleTubedAnnularNeckData.toAnnularCInfFramedSphere`**:
Preserves `bijective_fderiv` everywhere on `SphereS2 × ClosedD2`! -/
theorem DoubleTubedAnnularNeckData.bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hL_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (L.framing (x, v)) ∘ annularSphereLocalFramedMap4D L x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
    let D := N.toAnnularCInfFramedSphere
    ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  intro D x v
  let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
  let g2 := G.shiftFrame v₂ r₀ hr₀ hb₂
  let gNeg := g2.reverseOrientZ
  have hgPos_bij := fun x' v' => G.shiftFrame_bijective_fderiv hG_bij v₁ r₀ hr₀ hb₁ x' v'
  have hgNeg_bij := fun x' v' => g2.reverseOrientZ_bijective_fderiv
    (fun x'' v'' => G.shiftFrame_bijective_fderiv hG_bij v₂ r₀ hr₀ hb₂ x'' v'') x' v'
  have hne_s : ∀ q : Euc 3, q ∈ SphereS2 → q ≠ 0 := fun q hq h0 => by
    have hn := mem_sphere_zero_iff_norm.mp hq; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  -- Helper for the 3 non-neck zones where `D` agrees locally with `S.extMap (F (sphereLocalParam4D x u), v)`
  have hzone_bij : ∀ (S : AnnularCInfFramedSphere M K)
      (hS_bij : ∀ (x' : SphereS2) (v' : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (S.framing (x', v')) ∘ annularSphereLocalFramedMap4D S x')
          (euc2ProdToEuc4 (sphereLocalCoord4D x', v'.1))))
      (x₁ : SphereS2) (τ : Euc 2 → Euc 2),
      τ (sphereLocalCoord4D x) = sphereLocalCoord4D x₁ →
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D x) →
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D x)).toLinearMap →
      D.framing (x, v) = S.framing (x₁, v) →
      (∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
        annularSphereLocalFramedMap4D D x z =
          annularSphereLocalFramedMap4D S x₁ (euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    intro S hS_bij x₁ τ hτ_pt hτ_cd hτ_det hfr_eq hev
    let Ψ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    let z₁ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1)
    have hΨ_z₀ : Ψ z₀ = z₁ := by
      dsimp only [Ψ, z₀, z₁]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hτ_pt]
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ z₀ := by
      have hp1 : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) z₀ :=
        contDiffAt_fst.comp z₀ euc4ToEuc2ProdCLE_a5d.contDiff.contDiffAt
      have hp2 : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) z₀ :=
        contDiffAt_snd.comp z₀ euc4ToEuc2ProdCLE_a5d.contDiff.contDiffAt
      have h1 : (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D x := by
        dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact euc4ToEuc2ProdCLE_a5d.symm.contDiff.contDiffAt.comp z₀ (((h1 ▸ hτ_cd).comp z₀ hp1).prodMk hp2)
    have hΨ_bij : Function.Bijective (fderiv ℝ Ψ z₀) := by
      have hτ_bij : Function.Bijective (fderiv ℝ τ (sphereLocalCoord4D x)) :=
        bijective_of_det_ne_zero_euc2_a5d _ hτ_det.ne'
      have hfd_Ψ : HasFDerivAt Ψ
          (euc4ToEuc2ProdCLE_a5d.symm.toContinuousLinearMap.comp
            (((fderiv ℝ τ (sphereLocalCoord4D x)).comp
              ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_a5d.toContinuousLinearMap)).prod
              ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_a5d.toContinuousLinearMap))) z₀ := by
        have h1 : (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D x := by
          dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hf1 : HasFDerivAt (fun z : Euc4 => τ (euc4ToEuc2Prod z).1)
            ((fderiv ℝ τ (sphereLocalCoord4D x)).comp
              ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_a5d.toContinuousLinearMap)) z₀ := by
          have hcomp := ((h1 ▸ hτ_cd).differentiableAt (by simp)).hasFDerivAt.comp z₀
            ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_a5d.toContinuousLinearMap).hasFDerivAt
          rwa [h1] at hcomp
        have hf2 : HasFDerivAt (fun z : Euc4 => (euc4ToEuc2Prod z).2)
            ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_a5d.toContinuousLinearMap) z₀ :=
          (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2) |>.comp euc4ToEuc2ProdCLE_a5d.toContinuousLinearMap).hasFDerivAt
        exact euc4ToEuc2ProdCLE_a5d.symm.hasFDerivAt.comp z₀ (hf1.prodMk hf2)
      rw [hfd_Ψ.fderiv]
      have hprod_bij : Function.Bijective (fun p : Euc 2 × Euc 2 => (fderiv ℝ τ (sphereLocalCoord4D x) p.1, p.2)) :=
        ⟨fun a b h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (hτ_bij.1 h1) h2,
         fun p => let ⟨u, hu⟩ := hτ_bij.2 p.1; ⟨(u, p.2), Prod.ext hu rfl⟩⟩
      exact euc4ToEuc2ProdCLE_a5d.symm.bijective.comp (hprod_bij.comp euc4ToEuc2ProdCLE_a5d.bijective)
    have hS_diff : DifferentiableAt ℝ (chartAt Euc4 (S.framing (x₁, v)) ∘ annularSphereLocalFramedMap4D S x₁) z₁ := by
      have hval : annularSphereLocalFramedMap4D S x₁ z₁ = S.framing (x₁, v) := by
        dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D, z₁]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change S.extMap (sphereLocalParam4D x₁ (sphereLocalCoord4D x₁), v.1) = S.framing (x₁, v)
        rw [sphereLocalParam4D_apply_coord]; exact S.extMap_eq x₁ v
      have hmd := (contMDiff_annularSphereLocalFramedMap4D S x₁).contMDiffAt (x := z₁)
      have hc := (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (S.framing (x₁, v)))).contMDiffAt
        (x := annularSphereLocalFramedMap4D S x₁ z₁)
        ((chartAt Euc4 (S.framing (x₁, v))).open_source.mem_nhds
          (by rw [hval]; exact mem_chart_source Euc4 (S.framing (x₁, v))))
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp z₁ hmd)).differentiableAt (by simp)
    have hev_c : (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x) =ᶠ[𝓝 z₀]
        (chartAt Euc4 (S.framing (x₁, v)) ∘ annularSphereLocalFramedMap4D S x₁) ∘ Ψ := by
      filter_upwards [hev] with z hz
      simp only [Function.comp_apply, hfr_eq, hz, Ψ]
    have hfd_eq : fderiv ℝ (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x) z₀ =
        (fderiv ℝ (chartAt Euc4 (S.framing (x₁, v)) ∘ annularSphereLocalFramedMap4D S x₁) z₁).comp (fderiv ℝ Ψ z₀) := by
      have hcomp := ((hΨ_z₀.symm ▸ hS_diff).hasFDerivAt.comp z₀ (hΨ_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_c
      simpa [hΨ_z₀] using hcomp.fderiv
    rw [hfd_eq]
    exact (hS_bij x₁ v).comp hΨ_bij
  have hparam_cont : Continuous (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2) :=
    (PiLp.continuous_apply 2 _ 2).comp ((contDiff_sphereLocalParam4D' x).continuous.comp
      (continuous_fst.comp euc4ToEuc2ProdCLE_a5d.continuous))
  have hz0_eq : (sphereLocalParam4D x (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).1) 2 = x.1 2 := by
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
  by_cases hN : 9 / 16 < x.1 2
  · let x₁ : SphereS2 := ⟨doubleCapNorth x.1, doubleCapNorth_mem_sphere hN⟩
    obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleCapNorth_local_diffeo_a5d x hN
    refine hzone_bij gPos hgPos_bij x₁ τ hτ_pt hτ_cd hτ_det ?_ ?_
    · change N.extMapRaw (x.1, v.1) = gPos.framing (x₁, v)
      have hEq := N.extMapRaw_eq_north (p := (x.1, v.1)) (hne_s x.1 x.2) (by rw [unitVec3_of_mem_sphere x.2]; exact hN)
      rw [hEq, unitVec3_of_mem_sphere x.2]
      exact gPos.extMap_eq x₁ v
    · have h1 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
          9 / 16 < (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 :=
        (isOpen_Ioi.preimage hparam_cont).mem_nhds (by simp only [mem_preimage, mem_Ioi]; rw [hz0_eq]; exact hN)
      have h2 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
          doubleCapNorth (sphereLocalParam4D x (euc4ToEuc2Prod z).1) =
            sphereLocalParam4D x₁ (τ (euc4ToEuc2Prod z).1) :=
        ((continuous_fst.comp euc4ToEuc2ProdCLE_a5d.continuous).continuousAt.tendsto.mono_right
          (by change 𝓝 ((euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).1) ≤ _; rw [euc4ToEuc2Prod_euc2ProdToEuc4])).eventually hτ_ev
      filter_upwards [h1, h2] with z hz1 hz2
      change N.extMapRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
        gPos.extMap (sphereLocalParam4D x₁ (euc4ToEuc2Prod (euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))).2)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hm := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
      have hEq := N.extMapRaw_eq_north (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (hne_s _ hm) (by rw [unitVec3_of_mem_sphere hm]; exact hz1)
      rw [hEq, unitVec3_of_mem_sphere hm, hz2]
  · by_cases hS : x.1 2 < -9 / 16
    · let x₁ : SphereS2 := ⟨doubleCapSouth x.1, doubleCapSouth_mem_sphere hS⟩
      obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleCapSouth_local_diffeo_a5d x hS
      refine hzone_bij gNeg hgNeg_bij x₁ τ hτ_pt hτ_cd hτ_det ?_ ?_
      · change N.extMapRaw (x.1, v.1) = gNeg.framing (x₁, v)
        have hEq := N.extMapRaw_eq_south (p := (x.1, v.1)) (hne_s x.1 x.2) (by rw [unitVec3_of_mem_sphere x.2]; exact hS)
        rw [hEq, unitVec3_of_mem_sphere x.2]
        exact gNeg.extMap_eq x₁ v
      · have h1 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
            (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 < -9 / 16 :=
          (isOpen_Iio.preimage hparam_cont).mem_nhds (by simp only [mem_preimage, mem_Iio]; rw [hz0_eq]; exact hS)
        have h2 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
            doubleCapSouth (sphereLocalParam4D x (euc4ToEuc2Prod z).1) =
              sphereLocalParam4D x₁ (τ (euc4ToEuc2Prod z).1) :=
          ((continuous_fst.comp euc4ToEuc2ProdCLE_a5d.continuous).continuousAt.tendsto.mono_right
            (by change 𝓝 ((euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).1) ≤ _; rw [euc4ToEuc2Prod_euc2ProdToEuc4])).eventually hτ_ev
        filter_upwards [h1, h2] with z hz1 hz2
        change N.extMapRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
          gNeg.extMap (sphereLocalParam4D x₁ (euc4ToEuc2Prod (euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))).1,
            (euc4ToEuc2Prod (euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))).2)
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hm := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
        have hEq := N.extMapRaw_eq_south (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
          (hne_s _ hm) (by rw [unitVec3_of_mem_sphere hm]; exact hz1)
        rw [hEq, unitVec3_of_mem_sphere hm, hz2]
    · push Not at hN hS
      by_cases hM : -7 / 16 < x.1 2 ∧ x.1 2 < 7 / 16
      · have habs : |x.1 2| < 7 / 16 := abs_lt.mpr ⟨by linarith [hM.1], hM.2⟩
        let x₁ : SphereS2 := ⟨doubleBeltMid x.1, doubleBeltMid_mem_sphere habs⟩
        obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleBeltMid_local_diffeo_a5d x habs
        refine hzone_bij L hL_bij x₁ τ hτ_pt hτ_cd hτ_det ?_ ?_
        · change N.extMapRaw (x.1, v.1) = L.framing (x₁, v)
          have hEq := N.extMapRaw_eq_mid (p := (x.1, v.1)) (hne_s x.1 x.2)
            (by rw [unitVec3_of_mem_sphere x.2]; exact hM.1) (by rw [unitVec3_of_mem_sphere x.2]; exact hM.2)
          rw [hEq, unitVec3_of_mem_sphere x.2]
          exact L.extMap_eq x₁ v
        · have h1 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
              (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 ∈ Ioo (-7 / 16 : ℝ) (7 / 16) :=
            (isOpen_Ioo.preimage hparam_cont).mem_nhds (by simp only [mem_preimage, mem_Ioo]; rw [hz0_eq]; exact hM)
          have h2 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
              doubleBeltMid (sphereLocalParam4D x (euc4ToEuc2Prod z).1) =
                sphereLocalParam4D x₁ (τ (euc4ToEuc2Prod z).1) :=
            ((continuous_fst.comp euc4ToEuc2ProdCLE_a5d.continuous).continuousAt.tendsto.mono_right
              (by change 𝓝 ((euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).1) ≤ _; rw [euc4ToEuc2Prod_euc2ProdToEuc4])).eventually hτ_ev
          filter_upwards [h1, h2] with z hz1 hz2
          change N.extMapRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
            L.extMap (sphereLocalParam4D x₁ (euc4ToEuc2Prod (euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))).1,
              (euc4ToEuc2Prod (euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))).2)
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hm := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
          have hEq := N.extMapRaw_eq_mid (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
            (hne_s _ hm) (by rw [unitVec3_of_mem_sphere hm]; exact hz1.1)
            (by rw [unitVec3_of_mem_sphere hm]; exact hz1.2)
          rw [hEq, unitVec3_of_mem_sphere hm, hz2]
      · by_cases hpos : 0 ≤ x.1 2
        · have hlo : 7 / 16 ≤ x.1 2 := by by_contra hlt; push Not at hlt; exact hM ⟨by linarith, hlt⟩
          have hfr : D.framing (x, v) = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (x.1, v.1)) := by
            change N.extMapRaw (x.1, v.1) = _
            have hEq := N.extMapRaw_eq_neck1 (p := (x.1, v.1)) (hne_s x.1 x.2)
              (by rw [unitVec3_of_mem_sphere x.2]; linarith) (by rw [unitVec3_of_mem_sphere x.2]; linarith)
            rw [hEq, unitVec3_of_mem_sphere x.2]
          have hev : (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x) =ᶠ[𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))]
              (chartAt Euc4 (N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (x.1, v.1))) ∘
                fun z : Euc4 => N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁
                  (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) := by
            have h1 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
                (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 ∈ Ioo (5 / 16 : ℝ) (11 / 16) :=
              (isOpen_Ioo.preimage hparam_cont).mem_nhds (by simp only [mem_preimage, mem_Ioo]; rw [hz0_eq]; exact ⟨by linarith, by linarith⟩)
            filter_upwards [h1] with z hz
            simp only [Function.comp_apply, hfr]
            congr 1
            change N.extMapRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
            have hm := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
            have hEq := N.extMapRaw_eq_neck1 (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
              (hne_s _ hm) (by rw [unitVec3_of_mem_sphere hm]; exact hz.1)
              (by rw [unitVec3_of_mem_sphere hm]; exact hz.2)
            rw [hEq, unitVec3_of_mem_sphere hm]
          rw [hev.fderiv_eq]
          exact N.neck₁_bij (x, v) (abs_le.mpr ⟨by linarith, by linarith⟩)
        · push Not at hpos
          have hhi : x.1 2 ≤ -7 / 16 := by by_contra hgt; push Not at hgt; exact hM ⟨hgt, by linarith⟩
          have hfr : D.framing (x, v) = N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (x.1, v.1)) := by
            change N.extMapRaw (x.1, v.1) = _
            have hEq := N.extMapRaw_eq_neck2 (p := (x.1, v.1)) (hne_s x.1 x.2)
              (by rw [unitVec3_of_mem_sphere x.2]; linarith) (by rw [unitVec3_of_mem_sphere x.2]; linarith)
            rw [hEq, unitVec3_of_mem_sphere x.2]
          have hev : (chartAt Euc4 (D.framing (x, v)) ∘ annularSphereLocalFramedMap4D D x) =ᶠ[𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))]
              (chartAt Euc4 (N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (x.1, v.1))) ∘
                fun z : Euc4 => N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂
                  (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))) := by
            have h1 : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)),
                (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 ∈ Ioo (-11 / 16 : ℝ) (-5 / 16) :=
              (isOpen_Ioo.preimage hparam_cont).mem_nhds (by simp only [mem_preimage, mem_Ioo]; rw [hz0_eq]; exact ⟨by linarith, by linarith⟩)
            filter_upwards [h1] with z hz
            simp only [Function.comp_apply, hfr]
            congr 1
            change N.extMapRaw (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
            have hm := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
            have hEq := N.extMapRaw_eq_neck2 (p := (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
              (hne_s _ hm) (by rw [unitVec3_of_mem_sphere hm]; exact hz.1)
              (by rw [unitVec3_of_mem_sphere hm]; exact hz.2)
            rw [hEq, unitVec3_of_mem_sphere hm]
          rw [hev.fderiv_eq]
          exact N.neck₂_bij (x, v) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- **Exact Algebraic Intersection Additivity & Duality for Symmetric Double-Tubed Annular Spheres
(`doubleTube_algebraic_duality_annular_4d`)**:
For ANY smooth parametrized surface `(α, X)` avoiding both closed neck belts (`|w 2 - 1/2| ≤ 1/8`
and `|w 2 + 1/2| ≤ 1/8`), and meeting `L` inside `|w 2| < 3/4`, `gPos` inside `w 2 > -1/4`, and
`gNeg` inside `w 2 < 1/4`:
1. The crossings of `α` with `dual := N.toAnnularCInfFramedSphere` are in **exact sign-preserving
   bijection** with `(α ∩ L) ⊕ (α ∩ gPos) ⊕ (α ∩ gNeg)`!
2. Transversality at every crossing is preserved identically!
3. **`∑(α ∩ dual) = ∑(α ∩ L) + ∑(α ∩ gPos) + ∑(α ∩ gNeg)`** — so whenever
   `∑(α ∩ gPos) + ∑(α ∩ gNeg) = 0`, **`∑(α ∩ dual) = ∑(α ∩ L)`**!! -/
theorem doubleTube_algebraic_duality_annular_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {X : Type*} (α : X → M) (α_loc : X → Euc 2 → M) (x_coord : X → Euc 2)
    (hα_loc_eq : ∀ a : X, α_loc a (x_coord a) = α a)
    (hAvoidNeck₁ : ∀ (a : X) (w : SphereS2), |w.1 2 - 1 / 2| ≤ 1 / 8 →
      α a ≠ N.toAnnularCInfFramedSphere.core w)
    (hAvoidNeck₂ : ∀ (a : X) (w : SphereS2), |w.1 2 + 1 / 2| ≤ 1 / 8 →
      α a ≠ N.toAnnularCInfFramedSphere.core w)
    (hL_mid : ∀ (a : X) (w : SphereS2), α a = L.core w → |w.1 2| < 3 / 4)
    (hgPos_north : ∀ (a : X) (w : SphereS2), α a = (G.shiftFrame v₁ r₀ hr₀ hb₁).core w → -1 / 4 < w.1 2)
    (hgNeg_south : ∀ (a : X) (w : SphereS2), α a = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ.core w → w.1 2 < 1 / 4)
    (hfinL : {p : X × SphereS2 | α p.1 = L.core p.2}.Finite)
    (hfinP : {p : X × SphereS2 | α p.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core p.2}.Finite)
    (hfinN : {p : X × SphereS2 | α p.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ.core p.2}.Finite) :
    let D := N.toAnnularCInfFramedSphere
    let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
    let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ
    ∃ (hfinD : {p : X × SphereS2 | α p.1 = D.core p.2}.Finite),
      (∀ p : X × SphereS2, α p.1 = D.core p.2 →
        (∃ w : SphereS2, α p.1 = L.core w ∧
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D D p.2)
            (x_coord p.1) (sphereLocalCoord4D p.2) =
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D L w)
            (x_coord p.1) (sphereLocalCoord4D w)) ∨
        (∃ w : SphereS2, α p.1 = gPos.core w ∧
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D D p.2)
            (x_coord p.1) (sphereLocalCoord4D p.2) =
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D gPos w)
            (x_coord p.1) (sphereLocalCoord4D w)) ∨
        (∃ w : SphereS2, α p.1 = gNeg.core w ∧
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D D p.2)
            (x_coord p.1) (sphereLocalCoord4D p.2) =
          manifoldTransverseSign4D orient (α_loc p.1) (annularSphereLocalCoreMap4D gNeg w)
            (x_coord p.1) (sphereLocalCoord4D w))) ∧
      (let : Fintype {p : X × SphereS2 | α p.1 = D.core p.2} := hfinD.fintype
       let : Fintype {p : X × SphereS2 | α p.1 = L.core p.2} := hfinL.fintype
       let : Fintype {p : X × SphereS2 | α p.1 = gPos.core p.2} := hfinP.fintype
       let : Fintype {p : X × SphereS2 | α p.1 = gNeg.core p.2} := hfinN.fintype
       (∑ p : {p : X × SphereS2 | α p.1 = D.core p.2},
         manifoldTransverseSign4D orient (α_loc p.1.1) (annularSphereLocalCoreMap4D D p.1.2)
           (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) =
       (∑ p : {p : X × SphereS2 | α p.1 = L.core p.2},
         manifoldTransverseSign4D orient (α_loc p.1.1) (annularSphereLocalCoreMap4D L p.1.2)
           (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) +
       (∑ p : {p : X × SphereS2 | α p.1 = gPos.core p.2},
         manifoldTransverseSign4D orient (α_loc p.1.1) (annularSphereLocalCoreMap4D gPos p.1.2)
           (x_coord p.1.1) (sphereLocalCoord4D p.1.2)) +
       (∑ p : {p : X × SphereS2 | α p.1 = gNeg.core p.2},
         manifoldTransverseSign4D orient (α_loc p.1.1) (annularSphereLocalCoreMap4D gNeg p.1.2)
           (x_coord p.1.1) (sphereLocalCoord4D p.1.2))) := by
  classical
  intro D gPos gNeg
  have hne_s : ∀ q : Euc 3, q ∈ SphereS2 → q ≠ 0 := fun q hq h0 => by
    have hn := mem_sphere_zero_iff_norm.mp hq; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  -- Helper: sign preservation under orientation-preserving local sphere diffeo `τ`
  have hsign_zone : ∀ (S : AnnularCInfFramedSphere M K) (a : X) (w w₁ : SphereS2) (τ : Euc 2 → Euc 2),
      α a = S.core w₁ →
      τ (sphereLocalCoord4D w) = sphereLocalCoord4D w₁ →
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w) →
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w)).toLinearMap →
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w),
        annularSphereLocalCoreMap4D D w u = annularSphereLocalCoreMap4D S w₁ (τ u)) →
      manifoldTransverseSign4D orient (α_loc a) (annularSphereLocalCoreMap4D D w) (x_coord a) (sphereLocalCoord4D w) =
        manifoldTransverseSign4D orient (α_loc a) (annularSphereLocalCoreMap4D S w₁) (x_coord a) (sphereLocalCoord4D w₁) := by
    intro S a w w₁ τ hhit hτ_pt hτ_cd hτ_det hev
    let e := chartAt Euc4 (α_loc a (x_coord a))
    unfold manifoldTransverseSign4D; dsimp only
    congr 1
    have hev_e : (e ∘ annularSphereLocalCoreMap4D D w) =ᶠ[𝓝 (sphereLocalCoord4D w)]
        ((e ∘ annularSphereLocalCoreMap4D S w₁) ∘ τ) := hev.mono fun u hu => congrArg e hu
    have hfd_eq : fderiv ℝ (e ∘ annularSphereLocalCoreMap4D D w) (sphereLocalCoord4D w) =
        fderiv ℝ ((e ∘ annularSphereLocalCoreMap4D S w₁) ∘ τ) (sphereLocalCoord4D w) :=
      hev_e.fderiv_eq
    have hts1 : transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α_loc a)
        (e ∘ annularSphereLocalCoreMap4D D w) (x_coord a) (sphereLocalCoord4D w) =
        transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ α_loc a)
        ((e ∘ annularSphereLocalCoreMap4D S w₁) ∘ τ) (x_coord a) (sphereLocalCoord4D w) := by
      unfold transverseSign transverseDiffMap; rw [hfd_eq]
    rw [hts1]
    have hsrc : annularSphereLocalCoreMap4D S w₁ (sphereLocalCoord4D w₁) ∈ e.source := by
      rw [annularSphereLocalCoreMap4D_apply_coord, ← hhit, ← hα_loc_eq a]
      exact mem_chart_source Euc4 _
    have hS_diff : DifferentiableAt ℝ (e ∘ annularSphereLocalCoreMap4D S w₁) (sphereLocalCoord4D w₁) := by
      have hmd := (contMDiff_annularSphereLocalCoreMap4D S w₁).contMDiffAt (x := sphereLocalCoord4D w₁)
      have hc := (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α_loc a (x_coord a)))).contMDiffAt
        (e.open_source.mem_nhds hsrc)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (sphereLocalCoord4D w₁) hmd)).differentiableAt (by simp)
    have hts2 := transverseSign_comp_diffeo_right_a5d
      (f₁ := e ∘ α_loc a) (f₂ := e ∘ annularSphereLocalCoreMap4D S w₁) (τ := τ)
      (x := x_coord a) (y := sphereLocalCoord4D w) (hτ_pt.symm ▸ hS_diff)
      (hτ_cd.differentiableAt (by simp))
    rw [hts2, if_pos hτ_det, one_mul, hτ_pt]
  -- Core evaluation formulas on the 3 open zones + sign preservation lemmas
  have hD_north : ∀ (w : SphereS2) (hw : 9 / 16 < w.1 2),
      D.core w = gPos.core ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩ := fun w hw => by
    change N.extMapRaw (w.1, 0) = _
    have hEq := N.extMapRaw_eq_north (p := (w.1, 0)) (hne_s w.1 w.2) (by rw [unitVec3_of_mem_sphere w.2]; exact hw)
    rw [hEq, unitVec3_of_mem_sphere w.2]
    exact gPos.extMap_eq ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
  have hD_mid : ∀ (w : SphereS2) (hw : |w.1 2| < 7 / 16),
      D.core w = L.core ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩ := fun w hw => by
    have h := abs_lt.mp hw
    change N.extMapRaw (w.1, 0) = _
    have hEq := N.extMapRaw_eq_mid (p := (w.1, 0)) (hne_s w.1 w.2)
      (by rw [unitVec3_of_mem_sphere w.2]; linarith [h.1]) (by rw [unitVec3_of_mem_sphere w.2]; exact h.2)
    rw [hEq, unitVec3_of_mem_sphere w.2]
    exact L.extMap_eq ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
  have hD_south : ∀ (w : SphereS2) (hw : w.1 2 < -9 / 16),
      D.core w = gNeg.core ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩ := fun w hw => by
    change N.extMapRaw (w.1, 0) = _
    have hEq := N.extMapRaw_eq_south (p := (w.1, 0)) (hne_s w.1 w.2) (by rw [unitVec3_of_mem_sphere w.2]; exact hw)
    rw [hEq, unitVec3_of_mem_sphere w.2]
    exact gNeg.extMap_eq ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
  have hsign_north : ∀ (a : X) (w : SphereS2) (hw : 9 / 16 < w.1 2), α a = D.core w →
      manifoldTransverseSign4D orient (α_loc a) (annularSphereLocalCoreMap4D D w) (x_coord a) (sphereLocalCoord4D w) =
      manifoldTransverseSign4D orient (α_loc a)
        (annularSphereLocalCoreMap4D gPos ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩)
        (x_coord a) (sphereLocalCoord4D ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩) := by
    intro a w hw hhit
    let w₁ : SphereS2 := ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere hw⟩
    obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleCapNorth_local_diffeo_a5d w hw
    refine hsign_zone gPos a w w₁ τ (hhit.trans (hD_north w hw)) hτ_pt hτ_cd hτ_det ?_
    have hcont : Continuous (fun u : Euc 2 => (sphereLocalParam4D w u) 2) :=
      (PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D' w).continuous
    have hopen : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w), 9 / 16 < (sphereLocalParam4D w u) 2 :=
      (isOpen_Ioi.preimage hcont).mem_nhds (by change 9 / 16 < (sphereLocalParam4D w (sphereLocalCoord4D w)) 2; rw [sphereLocalParam4D_apply_coord]; exact hw)
    filter_upwards [hopen, hτ_ev] with u hu1 hu2
    change N.extMapRaw (sphereLocalParam4D w u, 0) = gPos.extMap (sphereLocalParam4D w₁ (τ u), 0)
    have hm := sphereLocalParam4D_mem_sphere w u
    have hEq := N.extMapRaw_eq_north (p := (sphereLocalParam4D w u, 0)) (hne_s _ hm) (by rw [unitVec3_of_mem_sphere hm]; exact hu1)
    rw [hEq, unitVec3_of_mem_sphere hm, hu2]
  have hsign_mid : ∀ (a : X) (w : SphereS2) (hw : |w.1 2| < 7 / 16), α a = D.core w →
      manifoldTransverseSign4D orient (α_loc a) (annularSphereLocalCoreMap4D D w) (x_coord a) (sphereLocalCoord4D w) =
      manifoldTransverseSign4D orient (α_loc a)
        (annularSphereLocalCoreMap4D L ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩)
        (x_coord a) (sphereLocalCoord4D ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩) := by
    intro a w hw hhit
    let w₁ : SphereS2 := ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere hw⟩
    obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleBeltMid_local_diffeo_a5d w hw
    refine hsign_zone L a w w₁ τ (hhit.trans (hD_mid w hw)) hτ_pt hτ_cd hτ_det ?_
    have hcont : Continuous (fun u : Euc 2 => (sphereLocalParam4D w u) 2) :=
      (PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D' w).continuous
    have hopen : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w), (sphereLocalParam4D w u) 2 ∈ Ioo (-7 / 16 : ℝ) (7 / 16) :=
      (isOpen_Ioo.preimage hcont).mem_nhds (by
        change (sphereLocalParam4D w (sphereLocalCoord4D w)) 2 ∈ Ioo _ _
        rw [sphereLocalParam4D_apply_coord]; exact ⟨by linarith [(abs_lt.mp hw).1], (abs_lt.mp hw).2⟩)
    filter_upwards [hopen, hτ_ev] with u hu1 hu2
    change N.extMapRaw (sphereLocalParam4D w u, 0) = L.extMap (sphereLocalParam4D w₁ (τ u), 0)
    have hm := sphereLocalParam4D_mem_sphere w u
    have hEq := N.extMapRaw_eq_mid (p := (sphereLocalParam4D w u, 0)) (hne_s _ hm)
      (by rw [unitVec3_of_mem_sphere hm]; exact hu1.1) (by rw [unitVec3_of_mem_sphere hm]; exact hu1.2)
    rw [hEq, unitVec3_of_mem_sphere hm, hu2]
  have hsign_south : ∀ (a : X) (w : SphereS2) (hw : w.1 2 < -9 / 16), α a = D.core w →
      manifoldTransverseSign4D orient (α_loc a) (annularSphereLocalCoreMap4D D w) (x_coord a) (sphereLocalCoord4D w) =
      manifoldTransverseSign4D orient (α_loc a)
        (annularSphereLocalCoreMap4D gNeg ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩)
        (x_coord a) (sphereLocalCoord4D ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩) := by
    intro a w hw hhit
    let w₁ : SphereS2 := ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere hw⟩
    obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := doubleCapSouth_local_diffeo_a5d w hw
    refine hsign_zone gNeg a w w₁ τ (hhit.trans (hD_south w hw)) hτ_pt hτ_cd hτ_det ?_
    have hcont : Continuous (fun u : Euc 2 => (sphereLocalParam4D w u) 2) :=
      (PiLp.continuous_apply 2 _ 2).comp (contDiff_sphereLocalParam4D' w).continuous
    have hopen : ∀ᶠ u in 𝓝 (sphereLocalCoord4D w), (sphereLocalParam4D w u) 2 < -9 / 16 :=
      (isOpen_Iio.preimage hcont).mem_nhds (by change (sphereLocalParam4D w (sphereLocalCoord4D w)) 2 < -9 / 16; rw [sphereLocalParam4D_apply_coord]; exact hw)
    filter_upwards [hopen, hτ_ev] with u hu1 hu2
    change N.extMapRaw (sphereLocalParam4D w u, 0) = gNeg.extMap (sphereLocalParam4D w₁ (τ u), 0)
    have hm := sphereLocalParam4D_mem_sphere w u
    have hEq := N.extMapRaw_eq_south (p := (sphereLocalParam4D w u, 0)) (hne_s _ hm) (by rw [unitVec3_of_mem_sphere hm]; exact hu1)
    rw [hEq, unitVec3_of_mem_sphere hm, hu2]
  -- Construct exact inverses of `doubleCapNorth` (`-1/4 < z'`), `doubleBeltMid` (`|z'| < 3/4`), `doubleCapSouth` (`z' < 1/4`)!
  have hinv_north_ex : ∀ w' : SphereS2, -1 / 4 < w'.1 2 →
      ∃ w : SphereS2, 5 / 8 < w.1 2 ∧ doubleCapNorth w.1 = w'.1 := fun w' hw' => by
    have hw'_le1 : w'.1 2 ≤ 1 := (abs_le.mp (by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w'.1 (2 : Fin 3)).trans
        (mem_sphere_zero_iff_norm.mp w'.2).le)).2
    have hz_ex : ∃ z : ℝ, 5 / 8 < z ∧ z ≤ 1 ∧ doubleCapLatNorth z = w'.1 2 := by
      have h58 : doubleCapLatNorth (5 / 8) = -1 / 4 := by rw [doubleCapLatNorth_of_le (by norm_num)]; norm_num
      have h1 : doubleCapLatNorth 1 = 1 := by rw [doubleCapLatNorth_of_ge (by norm_num)]; norm_num
      have him := intermediate_value_Icc (a := (5 / 8 : ℝ)) (b := 1) (by norm_num)
        contDiff_doubleCapLatNorth.continuous.continuousOn
      have hmem : w'.1 2 ∈ Set.Icc (doubleCapLatNorth (5 / 8)) (doubleCapLatNorth 1) :=
        ⟨by linarith [h58], by linarith [h1]⟩
      rcases him hmem with ⟨z, ⟨hz1, hz2⟩, hz_eq⟩
      have hgt : 5 / 8 < z := lt_of_le_of_ne hz1 (fun heq => by rw [← heq, h58] at hz_eq; linarith)
      exact ⟨z, hgt, hz2, hz_eq⟩
    rcases hz_ex with ⟨z, hz58, hz1, hz_eq⟩
    have hsc_pos : 0 < doubleCapScaleNorth z := doubleCapScaleNorth_pos (by linarith)
    let w_vec : Euc 3 := WithLp.toLp 2 ![w'.1 0 / doubleCapScaleNorth z, w'.1 1 / doubleCapScaleNorth z, z]
    have hw_mem : w_vec ∈ SphereS2 := by
      have hsq' : w'.1 0 ^ 2 + w'.1 1 ^ 2 = 1 - w'.1 2 ^ 2 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w'.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [w_vec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have hsum : (w'.1 0 / doubleCapScaleNorth z) ^ 2 + (w'.1 1 / doubleCapScaleNorth z) ^ 2 + z ^ 2 = 1 := by
        have hsq := doubleCapScaleNorth_sq (by linarith) hz1
        have h1 : (w'.1 0 / doubleCapScaleNorth z) ^ 2 + (w'.1 1 / doubleCapScaleNorth z) ^ 2 =
            (1 - doubleCapLatNorth z ^ 2) / doubleCapScaleNorth z ^ 2 := by
          rw [hz_eq, ← hsq']; field_simp [hsc_pos.ne']
        rw [h1, ← hsq, mul_div_cancel_left₀ _ (sq_pos_of_pos hsc_pos).ne']; ring
      rw [hsum, Real.sqrt_one]
    refine ⟨⟨w_vec, hw_mem⟩, hz58, PiLp.ext fun i => ?_⟩
    match i with
    | 0 => simp [doubleCapNorth, w_vec, mul_div_cancel₀ _ hsc_pos.ne']
    | 1 => simp [doubleCapNorth, w_vec, mul_div_cancel₀ _ hsc_pos.ne']
    | 2 => simp [doubleCapNorth, w_vec, hz_eq]
  have hinv_mid_ex : ∀ w' : SphereS2, |w'.1 2| < 3 / 4 →
      ∃ w : SphereS2, |w.1 2| < 3 / 8 ∧ doubleBeltMid w.1 = w'.1 := fun w' hw' => by
    let z : ℝ := w'.1 2 / 2
    have hz_abs : |z| < 3 / 8 := by
      have h := abs_lt.mp hw'; dsimp only [z]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsc_pos : 0 < doubleBeltScale z := doubleBeltScale_pos (by linarith)
    let w_vec : Euc 3 := WithLp.toLp 2 ![w'.1 0 / doubleBeltScale z, w'.1 1 / doubleBeltScale z, z]
    have hw_mem : w_vec ∈ SphereS2 := by
      have hsq' : w'.1 0 ^ 2 + w'.1 1 ^ 2 = 1 - w'.1 2 ^ 2 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w'.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [w_vec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have hsum : (w'.1 0 / doubleBeltScale z) ^ 2 + (w'.1 1 / doubleBeltScale z) ^ 2 + z ^ 2 = 1 := by
        have hsq := doubleBeltScale_sq (by linarith : |z| < 7 / 16)
        have h1 : (w'.1 0 / doubleBeltScale z) ^ 2 + (w'.1 1 / doubleBeltScale z) ^ 2 =
            (1 - (2 * z) ^ 2) / doubleBeltScale z ^ 2 := by
          have hz2 : 2 * z = w'.1 2 := by dsimp only [z]; ring
          rw [hz2, ← hsq']; field_simp [hsc_pos.ne']
        rw [h1, ← hsq, mul_div_cancel_left₀ _ (sq_pos_of_pos hsc_pos).ne']; ring
      rw [hsum, Real.sqrt_one]
    refine ⟨⟨w_vec, hw_mem⟩, hz_abs, PiLp.ext fun i => ?_⟩
    match i with
    | 0 => simp [doubleBeltMid, w_vec, mul_div_cancel₀ _ hsc_pos.ne']
    | 1 => simp [doubleBeltMid, w_vec, mul_div_cancel₀ _ hsc_pos.ne']
    | 2 => simp [doubleBeltMid, w_vec, z]; ring
  have hinv_south_ex : ∀ w' : SphereS2, w'.1 2 < 1 / 4 →
      ∃ w : SphereS2, w.1 2 < -5 / 8 ∧ doubleCapSouth w.1 = w'.1 := fun w' hw' => by
    obtain ⟨wr, hwr, hEq⟩ := hinv_north_ex (reflectZSphereS2 w') (by change -1 / 4 < -w'.1 2; linarith)
    refine ⟨reflectZSphereS2 wr, by change -wr.1 2 < -5 / 8; linarith, ?_⟩
    change reflectZEuc3CLE (doubleCapNorth (reflectZEuc3CLE (reflectZEuc3CLE wr.1))) = w'.1
    have hr : ∀ x : Euc 3, reflectZEuc3CLE (reflectZEuc3CLE x) = x := fun x =>
      PiLp.ext fun i => match i with | 0 => by simp [reflectZEuc3CLE] | 1 => by simp [reflectZEuc3CLE] | 2 => by simp [reflectZEuc3CLE]
    rw [hr, hEq]; exact hr w'.1
  -- Injectivity of `doubleCapNorth` on `z > 5/8`, `doubleBeltMid` on `|z| < 3/8`, `doubleCapSouth` on `z < -5/8`!
  have hinj_north : ∀ w₁ w₂ : SphereS2, 5 / 8 < w₁.1 2 → 5 / 8 < w₂.1 2 →
      doubleCapNorth w₁.1 = doubleCapNorth w₂.1 → w₁ = w₂ := fun w₁ w₂ h1 h2 hEq => by
    have hz : w₁.1 2 = w₂.1 2 := strictMono_doubleCapLatNorth.injective (congrArg (fun x : Euc 3 => x 2) hEq)
    have hsc := (doubleCapScaleNorth_pos (by linarith : 9 / 16 < w₁.1 2)).ne'
    have h0 : w₁.1 0 = w₂.1 0 := by
      have h := congrArg (fun x : Euc 3 => x 0) hEq
      simp only [doubleCapNorth, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
      rw [← hz] at h; exact mul_left_cancel₀ hsc h
    have h1' : w₁.1 1 = w₂.1 1 := by
      have h := congrArg (fun x : Euc 3 => x 1) hEq
      simp only [doubleCapNorth, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h
      rw [← hz] at h; exact mul_left_cancel₀ hsc h
    exact Subtype.ext (PiLp.ext fun i => match i with | 0 => h0 | 1 => h1' | 2 => hz)
  have hinj_mid : ∀ w₁ w₂ : SphereS2, |w₁.1 2| < 3 / 8 → |w₂.1 2| < 3 / 8 →
      doubleBeltMid w₁.1 = doubleBeltMid w₂.1 → w₁ = w₂ := fun w₁ w₂ h1 h2 hEq => by
    have hz : w₁.1 2 = w₂.1 2 := by
      have h := congrArg (fun x : Euc 3 => x 2) hEq
      simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
      linarith
    have hsc := (doubleBeltScale_pos (by linarith : |w₁.1 2| < 7 / 16)).ne'
    have h0 : w₁.1 0 = w₂.1 0 := by
      have h := congrArg (fun x : Euc 3 => x 0) hEq
      simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
      rw [← hz] at h; exact mul_left_cancel₀ hsc h
    have h1' : w₁.1 1 = w₂.1 1 := by
      have h := congrArg (fun x : Euc 3 => x 1) hEq
      simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero] at h
      rw [← hz] at h; exact mul_left_cancel₀ hsc h
    exact Subtype.ext (PiLp.ext fun i => match i with | 0 => h0 | 1 => h1' | 2 => hz)
  have hinj_south : ∀ w₁ w₂ : SphereS2, w₁.1 2 < -5 / 8 → w₂.1 2 < -5 / 8 →
      doubleCapSouth w₁.1 = doubleCapSouth w₂.1 → w₁ = w₂ := fun w₁ w₂ h1 h2 hEq => by
    have hEq' : doubleCapNorth (reflectZSphereS2 w₁).1 = doubleCapNorth (reflectZSphereS2 w₂).1 :=
      reflectZEuc3CLE.injective hEq
    have hr := hinj_north (reflectZSphereS2 w₁) (reflectZSphereS2 w₂) (by change 5 / 8 < -w₁.1 2; linarith)
      (by change 5 / 8 < -w₂.1 2; linarith) hEq'
    rw [← reflectZSphereS2_invol w₁, ← reflectZSphereS2_invol w₂, hr]
  -- Every crossing `(a, w)` of `α` with `D` lies strictly in ONE of the 3 zones (`|w 2| < 3/8`, `w 2 > 5/8`, `w 2 < -5/8`)!
  have hzone_trichot : ∀ p : X × SphereS2, α p.1 = D.core p.2 →
      |p.2.1 2| < 3 / 8 ∨ 5 / 8 < p.2.1 2 ∨ p.2.1 2 < -5 / 8 := fun p hp => by
    by_cases h1 : 5 / 8 < p.2.1 2
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : 3 / 8 ≤ p.2.1 2
      · exact False.elim (hAvoidNeck₁ p.1 p.2 (abs_le.mpr ⟨by linarith, by linarith⟩) hp)
      · by_cases h3 : -3 / 8 < p.2.1 2
        · exact Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩)
        · by_cases h4 : -5 / 8 ≤ p.2.1 2
          · exact False.elim (hAvoidNeck₂ p.1 p.2 (abs_le.mpr ⟨by linarith, by linarith⟩) hp)
          · exact Or.inr (Or.inr (by linarith))
  -- Build the exact equivalence `eAll : (α ∩ D) ≃ ((α ∩ L) ⊕ (α ∩ gPos)) ⊕ (α ∩ gNeg)`!
  let SD := {p : X × SphereS2 | α p.1 = D.core p.2}
  let SL := {p : X × SphereS2 | α p.1 = L.core p.2}
  let SP := {p : X × SphereS2 | α p.1 = gPos.core p.2}
  let SN := {p : X × SphereS2 | α p.1 = gNeg.core p.2}
  let toSum : SD → (SL ⊕ SP) ⊕ SN := fun q =>
    if hM : |q.1.2.1 2| < 3 / 8 then
      Sum.inl (Sum.inl ⟨(q.1.1, ⟨doubleBeltMid q.1.2.1, doubleBeltMid_mem_sphere (by linarith)⟩),
        q.2.trans (hD_mid q.1.2 (by linarith))⟩)
    else if hP : 5 / 8 < q.1.2.1 2 then
      Sum.inl (Sum.inr ⟨(q.1.1, ⟨doubleCapNorth q.1.2.1, doubleCapNorth_mem_sphere (by linarith)⟩),
        q.2.trans (hD_north q.1.2 (by linarith))⟩)
    else
      have hS : q.1.2.1 2 < -5 / 8 := by
        rcases hzone_trichot q.1 q.2 with h | h | h
        · exact False.elim (hM h)
        · exact False.elim (hP h)
        · exact h
      Sum.inr ⟨(q.1.1, ⟨doubleCapSouth q.1.2.1, doubleCapSouth_mem_sphere (by linarith)⟩),
        q.2.trans (hD_south q.1.2 (by linarith))⟩
  let fromSum : (SL ⊕ SP) ⊕ SN → SD := fun s =>
    match s with
    | Sum.inl (Sum.inl q) =>
      let h := hinv_mid_ex q.1.2 (hL_mid q.1.1 q.1.2 q.2)
      let w := Classical.choose h
      have hw := Classical.choose_spec h
      ⟨(q.1.1, w), by
        change α q.1.1 = D.core w
        rw [hD_mid w (by linarith [hw.1])]
        have hEq : (⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (by linarith [hw.1])⟩ : SphereS2) = q.1.2 :=
          Subtype.ext hw.2
        rw [hEq]; exact q.2⟩
    | Sum.inl (Sum.inr q) =>
      let h := hinv_north_ex q.1.2 (hgPos_north q.1.1 q.1.2 q.2)
      let w := Classical.choose h
      have hw := Classical.choose_spec h
      ⟨(q.1.1, w), by
        change α q.1.1 = D.core w
        rw [hD_north w (by linarith [hw.1])]
        have hEq : (⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith [hw.1])⟩ : SphereS2) = q.1.2 :=
          Subtype.ext hw.2
        rw [hEq]; exact q.2⟩
    | Sum.inr q =>
      let h := hinv_south_ex q.1.2 (hgNeg_south q.1.1 q.1.2 q.2)
      let w := Classical.choose h
      have hw := Classical.choose_spec h
      have hw1 : w.1 2 < -5 / 8 := hw.1
      ⟨(q.1.1, w), by
        change α q.1.1 = D.core w
        rw [hD_south w (by linarith [hw1])]
        have hEq : (⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith [hw1])⟩ : SphereS2) = q.1.2 :=
          Subtype.ext hw.2
        rw [hEq]; exact q.2⟩
  let eAll : SD ≃ (SL ⊕ SP) ⊕ SN :=
    { toFun := toSum
      invFun := fromSum
      left_inv := fun q => by
        dsimp only [toSum]
        split_ifs with hM hP
        · dsimp only [fromSum]
          apply Subtype.ext
          exact Prod.ext rfl (by
            have hw := Classical.choose_spec (hinv_mid_ex
              ⟨doubleBeltMid q.1.2.1, doubleBeltMid_mem_sphere (by linarith)⟩
              (hL_mid q.1.1 _ (q.2.trans (hD_mid q.1.2 (by linarith)))))
            exact hinj_mid _ q.1.2 hw.1 hM hw.2)
        · dsimp only [fromSum]
          apply Subtype.ext
          exact Prod.ext rfl (by
            have hw := Classical.choose_spec (hinv_north_ex
              ⟨doubleCapNorth q.1.2.1, doubleCapNorth_mem_sphere (by linarith)⟩
              (hgPos_north q.1.1 _ (q.2.trans (hD_north q.1.2 (by linarith)))))
            exact hinj_north _ q.1.2 hw.1 hP hw.2)
        · have hS : q.1.2.1 2 < -5 / 8 := by
            rcases hzone_trichot q.1 q.2 with h | h | h
            · exact False.elim (hM h)
            · exact False.elim (hP h)
            · exact h
          dsimp only [fromSum]
          apply Subtype.ext
          exact Prod.ext rfl (by
            have hw := Classical.choose_spec (hinv_south_ex
              ⟨doubleCapSouth q.1.2.1, doubleCapSouth_mem_sphere (by linarith)⟩
              (hgNeg_south q.1.1 _ (q.2.trans (hD_south q.1.2 (by linarith)))))
            exact hinj_south _ q.1.2 hw.1 hS hw.2)
      right_inv := fun s => by
        rcases s with (q | q) | q
        · dsimp only [fromSum, toSum]
          have hw := Classical.choose_spec (hinv_mid_ex q.1.2 (hL_mid q.1.1 q.1.2 q.2))
          rw [dif_pos hw.1]
          congr 2; exact Subtype.ext (Prod.ext rfl (Subtype.ext hw.2))
        · dsimp only [fromSum, toSum]
          have hw := Classical.choose_spec (hinv_north_ex q.1.2 (hgPos_north q.1.1 q.1.2 q.2))
          have hnotM : ¬ |(Classical.choose (hinv_north_ex q.1.2 (hgPos_north q.1.1 q.1.2 q.2))).1 2| < 3 / 8 := by
            rw [abs_of_pos (by linarith [hw.1])]; linarith [hw.1]
          rw [dif_neg hnotM, dif_pos hw.1]
          congr 2; exact Subtype.ext (Prod.ext rfl (Subtype.ext hw.2))
        · dsimp only [fromSum, toSum]
          have hw := Classical.choose_spec (hinv_south_ex q.1.2 (hgNeg_south q.1.1 q.1.2 q.2))
          have hnotM : ¬ |(Classical.choose (hinv_south_ex q.1.2 (hgNeg_south q.1.1 q.1.2 q.2))).1 2| < 3 / 8 := by
            rw [abs_of_neg (by linarith [hw.1])]; linarith [hw.1]
          have hnotP : ¬ 5 / 8 < (Classical.choose (hinv_south_ex q.1.2 (hgNeg_south q.1.1 q.1.2 q.2))).1 2 := by
            linarith [hw.1]
          rw [dif_neg hnotM, dif_neg hnotP]
          congr 1; exact Subtype.ext (Prod.ext rfl (Subtype.ext hw.2)) }
  have : Finite SL := hfinL.to_subtype
  have : Finite SP := hfinP.to_subtype
  have : Finite SN := hfinN.to_subtype
  have hfinD : SD.Finite := Set.finite_coe_iff.mp (Finite.of_equiv _ eAll.symm)
  refine ⟨hfinD, ?_, ?_⟩
  · intro p hp
    rcases hzone_trichot p hp with hM | hP | hS
    · left
      exact ⟨⟨doubleBeltMid p.2.1, doubleBeltMid_mem_sphere (by linarith)⟩,
        hp.trans (hD_mid p.2 (by linarith)), hsign_mid p.1 p.2 (by linarith) hp⟩
    · right; left
      exact ⟨⟨doubleCapNorth p.2.1, doubleCapNorth_mem_sphere (by linarith)⟩,
        hp.trans (hD_north p.2 (by linarith)), hsign_north p.1 p.2 (by linarith) hp⟩
    · right; right
      exact ⟨⟨doubleCapSouth p.2.1, doubleCapSouth_mem_sphere (by linarith)⟩,
        hp.trans (hD_south p.2 (by linarith)), hsign_south p.1 p.2 (by linarith) hp⟩
  · letI : Fintype SD := hfinD.fintype
    letI : Fintype SL := hfinL.fintype
    letI : Fintype SP := hfinP.fintype
    letI : Fintype SN := hfinN.fintype
    let fSum : (SL ⊕ SP) ⊕ SN → ℤ := fun s =>
      match s with
      | Sum.inl (Sum.inl q) =>
        manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D L q.1.2)
          (x_coord q.1.1) (sphereLocalCoord4D q.1.2)
      | Sum.inl (Sum.inr q) =>
        manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D gPos q.1.2)
          (x_coord q.1.1) (sphereLocalCoord4D q.1.2)
      | Sum.inr q =>
        manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D gNeg q.1.2)
          (x_coord q.1.1) (sphereLocalCoord4D q.1.2)
    have hcongr : ∀ q : SD,
        manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D D q.1.2)
          (x_coord q.1.1) (sphereLocalCoord4D q.1.2) = fSum (eAll q) := fun q => by
      change _ = fSum (toSum q)
      dsimp only [toSum]
      split_ifs with hM hP
      · exact hsign_mid q.1.1 q.1.2 (by linarith) q.2
      · exact hsign_north q.1.1 q.1.2 (by linarith) q.2
      · have hS : q.1.2.1 2 < -5 / 8 := by
          rcases hzone_trichot q.1 q.2 with h | h | h
          · exact False.elim (hM h)
          · exact False.elim (hP h)
          · exact h
        exact hsign_south q.1.1 q.1.2 (by linarith) q.2
    calc (∑ q : SD, manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D D q.1.2)
            (x_coord q.1.1) (sphereLocalCoord4D q.1.2))
        = ∑ q : SD, fSum (eAll q) := Finset.sum_congr rfl fun q _ => hcongr q
      _ = ∑ s : (SL ⊕ SP) ⊕ SN, fSum s := Equiv.sum_comp eAll fSum
      _ = (∑ q : SL, manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D L q.1.2)
            (x_coord q.1.1) (sphereLocalCoord4D q.1.2)) +
          (∑ q : SP, manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D gPos q.1.2)
            (x_coord q.1.1) (sphereLocalCoord4D q.1.2)) +
          (∑ q : SN, manifoldTransverseSign4D orient (α_loc q.1.1) (annularSphereLocalCoreMap4D gNeg q.1.2)
            (x_coord q.1.1) (sphereLocalCoord4D q.1.2)) := by
          simp only [Fintype.sum_sum_type, fSum]

end Part3BDoubleTubedAnnularNecks

/-! ## Part 3C — Explicit 3-Stage Nullhomotopy Contraction (`doubleTubed_nullhomotopic_4d` &
`doubleTubed_to_cinfFramedSphere_4d`) -/

section Part3CNullhomotopyUpgrade

private def clamp01_a5d (s : ℝ) : ℝ := max 0 (min 1 s)

private lemma continuous_clamp01_a5d : Continuous clamp01_a5d :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01_a5d_nonneg (s : ℝ) : 0 ≤ clamp01_a5d s := le_max_left _ _

private lemma clamp01_a5d_le_one (s : ℝ) : clamp01_a5d s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma clamp01_a5d_eq_self {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : clamp01_a5d s = s := by
  unfold clamp01_a5d; rw [min_eq_right h1, max_eq_right h0]

private lemma clamp01_a5d_of_le_zero {s : ℝ} (h0 : s ≤ 0) : clamp01_a5d s = 0 := by
  unfold clamp01_a5d; rw [min_eq_right (by linarith), max_eq_left h0]

private lemma clamp01_a5d_of_one_le {s : ℝ} (h1 : 1 ≤ s) : clamp01_a5d s = 1 := by
  unfold clamp01_a5d; rw [min_eq_left h1, max_eq_right zero_le_one]

private def pinchRad_a5d (z : ℝ) : ℝ := max 0 (16 * |z| - 1)

private def pinchHeight_a5d (z : ℝ) : ℝ := max (-1) (min 1 (-48 * z))

private def pinchNeckModel_a5d (z : ℝ) (u : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![pinchRad_a5d z * u 0, pinchRad_a5d z * u 1, 0, pinchHeight_a5d z]

private lemma continuous_pinchNeckModel_a5d :
    Continuous (fun p : ℝ × Euc 2 => pinchNeckModel_a5d p.1 p.2) := by
  have hrad : Continuous (fun p : ℝ × Euc 2 => pinchRad_a5d p.1) :=
    continuous_const.max ((continuous_const.mul (continuous_abs.comp continuous_fst)).sub continuous_const)
  have hht : Continuous (fun p : ℝ × Euc 2 => pinchHeight_a5d p.1) :=
    continuous_const.max (continuous_const.min (continuous_const.mul continuous_fst))
  have hu0 : Continuous (fun p : ℝ × Euc 2 => p.2 0) :=
    (PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_snd
  have hu1 : Continuous (fun p : ℝ × Euc 2 => p.2 1) :=
    (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_snd
  have hpi : Continuous (fun p : ℝ × Euc 2 =>
      ![pinchRad_a5d p.1 * p.2 0, pinchRad_a5d p.1 * p.2 1, (0 : ℝ), pinchHeight_a5d p.1]) :=
    continuous_pi fun i => match i with
      | 0 => hrad.mul hu0 | 1 => hrad.mul hu1 | 2 => continuous_const | 3 => hht
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hpi

private def azim2_a5d (w : Euc 3) : Euc 2 :=
  let ρ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
  WithLp.toLp 2 ![w 0 / ρ, w 1 / ρ]

private lemma azim2_a5d_sq {w : Euc 3} (hρ : 0 < w 0 ^ 2 + w 1 ^ 2) :
    (azim2_a5d w) 0 ^ 2 + (azim2_a5d w) 1 ^ 2 = 1 := by
  have hsq : Real.sqrt (w 0 ^ 2 + w 1 ^ 2) ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt hρ.le
  have hne : Real.sqrt (w 0 ^ 2 + w 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
  simp only [azim2_a5d, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hne]; rw [hsq]

private lemma azim2_a5d_norm_le {w : Euc 3} : ‖azim2_a5d w‖ ≤ 1 := by
  by_cases hρ : 0 < w 0 ^ 2 + w 1 ^ 2
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [azim2_a5d_sq hρ, Real.sqrt_one]
  · push Not at hρ
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have haz : azim2_a5d w = 0 := PiLp.ext fun i => by
      match i with | 0 => simp [azim2_a5d, h0] | 1 => simp [azim2_a5d, h1]
    rw [haz, norm_zero]; exact zero_le_one

private lemma azim2_a5d_reflectZ (w : Euc 3) : azim2_a5d (reflectZEuc3CLE w) = azim2_a5d w := by
  refine PiLp.ext fun i => ?_
  match i with | 0 => rfl | 1 => rfl

private lemma continuousOn_azim2_a5d :
    ContinuousOn (fun w : SphereS2 => azim2_a5d w.1) {w : SphereS2 | |w.1 2| ≤ 9 / 16} := by
  have hw0 : Continuous (fun w : SphereS2 => w.1 0) :=
    (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_subtype_val
  have hw1 : Continuous (fun w : SphereS2 => w.1 1) :=
    (PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_subtype_val
  have hρc : Continuous (fun w : SphereS2 => Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)) :=
    Real.continuous_sqrt.comp ((hw0.pow 2).add (hw1.pow 2))
  have hρne : ∀ w : SphereS2, |w.1 2| ≤ 9 / 16 → Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2) ≠ 0 := fun w hw => by
    have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
    have hab := abs_le.mp hw
    exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
  have hpi : ContinuousOn (fun w : SphereS2 =>
      ![w.1 0 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2), w.1 1 / Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)])
      {w : SphereS2 | |w.1 2| ≤ 9 / 16} :=
    continuousOn_pi.mpr fun i => match i with
      | 0 => hw0.continuousOn.div hρc.continuousOn hρne
      | 1 => hw1.continuousOn.div hρc.continuousOn hρne
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp_continuousOn hpi

private lemma neckModelMapZ_core_at_pos_1_8 {c ε : ℝ} {w : SphereS2}
    (hz : 2 * (w.1 2 - c) = 1 / 8) :
    neckModelMapZ c ε (w.1, 0) =
      WithLp.toLp 2 ![(azim2_a5d w.1) 0, (azim2_a5d w.1) 1, 0, -1] := by
  have hR : neckR (1 / 8) = 1 := by unfold neckR; norm_num
  have hH : neckH (1 / 8) = -1 := neckH_of_ge le_rfl
  refine PiLp.ext fun i => ?_
  match i with
  | 0 =>
    simp only [neckModelMapZ, hz, hR, PiLp.zero_apply, mul_zero, zero_mul, add_zero, one_mul,
      azim2_a5d, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  | 1 =>
    simp only [neckModelMapZ, hz, hR, PiLp.zero_apply, mul_zero, zero_mul, add_zero, one_mul,
      azim2_a5d, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
  | 2 =>
    simp only [neckModelMapZ, PiLp.zero_apply, mul_zero,
      WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  | 3 =>
    simp only [neckModelMapZ, hz, hH, PiLp.zero_apply, mul_zero, zero_mul, add_zero,
      WithLp.ofLp_toLp, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]

private lemma neckModelMapZ_core_at_neg_1_8 {c ε : ℝ} {w : SphereS2}
    (hz : 2 * (w.1 2 - c) = -1 / 8) :
    neckModelMapZ c ε (w.1, 0) =
      WithLp.toLp 2 ![(azim2_a5d w.1) 0, (azim2_a5d w.1) 1, 0, 1] := by
  have hR : neckR (-1 / 8) = 1 := by unfold neckR; norm_num
  have hH : neckH (-1 / 8) = 1 := neckH_of_le le_rfl
  refine PiLp.ext fun i => ?_
  match i with
  | 0 =>
    simp only [neckModelMapZ, hz, hR, PiLp.zero_apply, mul_zero, zero_mul, add_zero, one_mul,
      azim2_a5d, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  | 1 =>
    simp only [neckModelMapZ, hz, hR, PiLp.zero_apply, mul_zero, zero_mul, add_zero, one_mul,
      azim2_a5d, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
  | 2 =>
    simp only [neckModelMapZ, PiLp.zero_apply, mul_zero,
      WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  | 3 =>
    simp only [neckModelMapZ, hz, hH, PiLp.zero_apply, mul_zero, zero_mul, add_zero,
      WithLp.ofLp_toLp, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]

private lemma doubleCapNorth_at_9_16 {w : SphereS2} (hz : w.1 2 = 9 / 16) :
    doubleCapNorth w.1 = southCapDisk (azim2_a5d w.1) := by
  have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 = 175 / 256 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow, hz] at h; linarith
  have hlat : doubleCapLatNorth (9 / 16) = -1 / 2 := by
    rw [doubleCapLatNorth_of_le (by norm_num)]; norm_num
  have hsc : doubleCapScaleNorth (9 / 16) = Real.sqrt (3 / 4) / Real.sqrt (175 / 256) := by
    unfold doubleCapScaleNorth
    have hnot : ¬ ((7 / 8 : ℝ) ≤ 9 / 16) := by norm_num
    rw [if_neg hnot, hlat]
    rw [show (1 - (-1 / 2 : ℝ) ^ 2) / (1 - (9 / 16 : ℝ) ^ 2) = (3 / 4 : ℝ) / (175 / 256) by norm_num]
    exact Real.sqrt_div (by norm_num) _
  have haz : (azim2_a5d w.1) 0 ^ 2 + (azim2_a5d w.1) 1 ^ 2 = 1 :=
    azim2_a5d_sq (by rw [hsq]; norm_num)
  refine PiLp.ext fun i => ?_
  match i with
  | 0 =>
    simp only [doubleCapNorth, southCapDisk, azim2_a5d, hz, hsc, hsq,
      WithLp.ofLp_toLp, Matrix.cons_val_zero]
    ring
  | 1 =>
    simp only [doubleCapNorth, southCapDisk, azim2_a5d, hz, hsc, hsq,
      WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  | 2 =>
    simp only [doubleCapNorth, southCapDisk, hz, hlat, haz,
      WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h14 : Real.sqrt (1 - 3 / 4 * 1) = 1 / 2 := by
      rw [show (1 - 3 / 4 * 1 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h14]; norm_num

private lemma doubleBeltMid_at_7_16 {w : SphereS2} (hz : w.1 2 = 7 / 16) :
    doubleBeltMid w.1 = northCapDiskL (azim2_a5d w.1) := by
  have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 = 207 / 256 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow, hz] at h; linarith
  have hsc : doubleBeltScale (7 / 16) = Real.sqrt (15 / 64) / Real.sqrt (207 / 256) := by
    unfold doubleBeltScale
    rw [show (1 - 4 * (7 / 16 : ℝ) ^ 2) / (1 - (7 / 16 : ℝ) ^ 2) = (15 / 64 : ℝ) / (207 / 256) by norm_num]
    exact Real.sqrt_div (by norm_num) _
  have haz : (azim2_a5d w.1) 0 ^ 2 + (azim2_a5d w.1) 1 ^ 2 = 1 :=
    azim2_a5d_sq (by rw [hsq]; norm_num)
  refine PiLp.ext fun i => ?_
  match i with
  | 0 =>
    simp only [doubleBeltMid, northCapDiskL, azim2_a5d, hz, hsc, hsq,
      WithLp.ofLp_toLp, Matrix.cons_val_zero]; ring
  | 1 =>
    simp only [doubleBeltMid, northCapDiskL, azim2_a5d, hz, hsc, hsq,
      WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  | 2 =>
    simp only [doubleBeltMid, northCapDiskL, hz, haz,
      WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [show (1 - 15 / 64 * 1 : ℝ) = (7 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma doubleBeltMid_at_neg_7_16 {w : SphereS2} (hz : w.1 2 = -7 / 16) :
    doubleBeltMid w.1 = southCapDiskL (azim2_a5d w.1) := by
  have hr := doubleBeltMid_at_7_16 (w := reflectZSphereS2 w) (by change -w.1 2 = 7 / 16; linarith)
  have hbm : doubleBeltMid (reflectZEuc3CLE w.1) = reflectZEuc3CLE (doubleBeltMid w.1) := by
    refine PiLp.ext fun i => ?_
    have hsc : doubleBeltScale (-w.1 2) = doubleBeltScale (w.1 2) := by
      unfold doubleBeltScale; rw [neg_sq]
    match i with
    | 0 => change doubleBeltScale (-w.1 2) * w.1 0 = doubleBeltScale (w.1 2) * w.1 0; rw [hsc]
    | 1 => change doubleBeltScale (-w.1 2) * w.1 1 = doubleBeltScale (w.1 2) * w.1 1; rw [hsc]
    | 2 => change 2 * (-w.1 2) = -(2 * w.1 2); ring
  have h1 : reflectZEuc3CLE (doubleBeltMid w.1) = northCapDiskL (azim2_a5d w.1) := by
    rw [← hbm]; simpa [reflectZSphereS2, azim2_a5d_reflectZ] using hr
  have h2 := congrArg reflectZEuc3CLE h1
  have hinv : ∀ x : Euc 3, reflectZEuc3CLE (reflectZEuc3CLE x) = x := fun x =>
    PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => by simp [reflectZEuc3CLE]
  rw [hinv] at h2; exact h2

private lemma doubleCapSouth_at_neg_9_16 {w : SphereS2} (hz : w.1 2 = -9 / 16) :
    doubleCapSouth w.1 = reflectZEuc3CLE (southCapDisk (azim2_a5d w.1)) := by
  unfold doubleCapSouth
  have h1 := doubleCapNorth_at_9_16 (w := reflectZSphereS2 w) (by change -w.1 2 = 9 / 16; linarith)
  simpa [reflectZSphereS2, azim2_a5d_reflectZ] using congrArg reflectZEuc3CLE h1

private lemma continuous_southCapDisk_a5d : Continuous southCapDisk := by
  have hc0 : Continuous (fun w : Euc 2 => w 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
  have hc1 : Continuous (fun w : Euc 2 => w 1) := PiLp.continuous_apply 2 _ (1 : Fin 2)
  have hpi : Continuous (fun w : Euc 2 =>
      ![Real.sqrt (3 / 4) * w 0, Real.sqrt (3 / 4) * w 1,
        -Real.sqrt (1 - 3 / 4 * (w 0 ^ 2 + w 1 ^ 2))]) :=
    continuous_pi fun i => match i with
      | 0 => continuous_const.mul hc0
      | 1 => continuous_const.mul hc1
      | 2 => (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul ((hc0.pow 2).add (hc1.pow 2))))).neg
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi

private lemma continuous_northCapDiskL_a5d : Continuous northCapDiskL := by
  have hc0 : Continuous (fun w : Euc 2 => w 0) := PiLp.continuous_apply 2 _ (0 : Fin 2)
  have hc1 : Continuous (fun w : Euc 2 => w 1) := PiLp.continuous_apply 2 _ (1 : Fin 2)
  have hpi : Continuous (fun w : Euc 2 =>
      ![Real.sqrt (15 / 64) * w 0, Real.sqrt (15 / 64) * w 1,
        Real.sqrt (1 - 15 / 64 * (w 0 ^ 2 + w 1 ^ 2))]) :=
    continuous_pi fun i => match i with
      | 0 => continuous_const.mul hc0
      | 1 => continuous_const.mul hc1
      | 2 => Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul ((hc0.pow 2).add (hc1.pow 2))))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi

private lemma continuous_southCapDiskL_a5d : Continuous southCapDiskL :=
  reflectZEuc3CLE.continuous.comp continuous_northCapDiskL_a5d

private lemma doubleCapNorth_mem_sphere_of_ge {w : SphereS2} (hw : 9 / 16 ≤ w.1 2) :
    doubleCapNorth w.1 ∈ SphereS2 := by
  rcases lt_or_eq_of_le hw with hlt | heq
  · exact doubleCapNorth_mem_sphere hlt
  · rw [doubleCapNorth_at_9_16 heq.symm]
    exact southCapDisk_mem_sphere ⟨azim2_a5d w.1, mem_closedBall_zero_iff.mpr azim2_a5d_norm_le⟩

private lemma doubleBeltMid_mem_sphere_of_le {w : SphereS2} (hw : |w.1 2| ≤ 7 / 16) :
    doubleBeltMid w.1 ∈ SphereS2 := by
  rcases lt_or_eq_of_le hw with hlt | heq
  · exact doubleBeltMid_mem_sphere hlt
  · rcases eq_or_eq_neg_of_abs_eq heq with hp | hn
    · rw [doubleBeltMid_at_7_16 hp]
      exact northCapDiskL_mem_sphere ⟨azim2_a5d w.1, mem_closedBall_zero_iff.mpr azim2_a5d_norm_le⟩
    · rw [doubleBeltMid_at_neg_7_16 (by linarith)]
      exact southCapDiskL_mem_sphere ⟨azim2_a5d w.1, mem_closedBall_zero_iff.mpr azim2_a5d_norm_le⟩

private lemma continuousOn_doubleCapNorth_ge :
    ContinuousOn (fun w : SphereS2 => doubleCapNorth w.1) {w : SphereS2 | 9 / 16 ≤ w.1 2} := by
  let A : Set SphereS2 := {w | 9 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 3 / 4}
  let B : Set SphereS2 := {w | 3 / 4 ≤ w.1 2}
  have hz_c : Continuous (fun w : SphereS2 => w.1 2) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val
  have hA : IsClosed A := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hB : IsClosed B := isClosed_le continuous_const hz_c
  have hcov : {w : SphereS2 | 9 / 16 ≤ w.1 2} = A ∪ B := by
    ext w; simp only [A, B, mem_union, mem_setOf_eq]; constructor
    · intro hw; rcases le_total (w.1 2) (3 / 4) with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr h
    · rintro (⟨hw, _⟩ | hw)
      · exact hw
      · linarith
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · have hsc : ContinuousOn (fun w : SphereS2 =>
        Real.sqrt ((1 - doubleCapLatNorth (w.1 2) ^ 2) / (1 - w.1 2 ^ 2))) A := by
      refine Real.continuous_sqrt.comp_continuousOn ?_
      refine (continuousOn_const.sub ((contDiff_doubleCapLatNorth.continuous.comp hz_c).pow 2).continuousOn).div
        (continuousOn_const.sub (hz_c.pow 2).continuousOn) fun w hw => by nlinarith [hw.1, hw.2]
    have h0 : Continuous (fun w : SphereS2 => w.1 0) :=
      (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_subtype_val
    have h1 : Continuous (fun w : SphereS2 => w.1 1) :=
      (PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_subtype_val
    have hpi : ContinuousOn (fun w : SphereS2 =>
        ![Real.sqrt ((1 - doubleCapLatNorth (w.1 2) ^ 2) / (1 - w.1 2 ^ 2)) * w.1 0,
          Real.sqrt ((1 - doubleCapLatNorth (w.1 2) ^ 2) / (1 - w.1 2 ^ 2)) * w.1 1,
          doubleCapLatNorth (w.1 2)]) A :=
      continuousOn_pi.mpr fun i => match i with
        | 0 => hsc.mul h0.continuousOn
        | 1 => hsc.mul h1.continuousOn
        | 2 => (contDiff_doubleCapLatNorth.continuous.comp hz_c).continuousOn
    refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp_continuousOn hpi).congr
      fun w hw => ?_
    have hnot : ¬ ((7 / 8 : ℝ) ≤ w.1 2) := by linarith [hw.2]
    simp only [doubleCapNorth, doubleCapScaleNorth, hnot, ↓reduceIte]; rfl
  · intro w hw
    exact (ContinuousAt.comp (g := doubleCapNorth) (f := fun q : SphereS2 => q.1)
      (contDiffAt_doubleCapNorth (by have : (3 / 4 : ℝ) ≤ w.1 2 := hw; linarith)).continuousAt
      continuous_subtype_val.continuousAt).continuousWithinAt

private lemma continuousOn_doubleBeltMid_le :
    ContinuousOn (fun w : SphereS2 => doubleBeltMid w.1) {w : SphereS2 | |w.1 2| ≤ 7 / 16} := by
  have hz_c : Continuous (fun w : SphereS2 => w.1 2) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val
  have h0 : Continuous (fun w : SphereS2 => w.1 0) :=
    (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp continuous_subtype_val
  have h1 : Continuous (fun w : SphereS2 => w.1 1) :=
    (PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_subtype_val
  have hsc : ContinuousOn (fun w : SphereS2 => doubleBeltScale (w.1 2)) {w : SphereS2 | |w.1 2| ≤ 7 / 16} :=
    Real.continuous_sqrt.comp_continuousOn
      ((continuousOn_const.sub (continuousOn_const.mul (hz_c.pow 2).continuousOn)).div
        (continuousOn_const.sub (hz_c.pow 2).continuousOn) fun w hw => by
          have hab := abs_le.mp (show |w.1 2| ≤ 7 / 16 from hw); exact ne_of_gt (by nlinarith [hab.1, hab.2]))
  have hpi : ContinuousOn (fun w : SphereS2 =>
      ![doubleBeltScale (w.1 2) * w.1 0, doubleBeltScale (w.1 2) * w.1 1, 2 * w.1 2])
      {w : SphereS2 | |w.1 2| ≤ 7 / 16} :=
    continuousOn_pi.mpr fun i => match i with
      | 0 => hsc.mul h0.continuousOn
      | 1 => hsc.mul h1.continuousOn
      | 2 => (continuous_const.mul hz_c).continuousOn
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp_continuousOn hpi

private def capGVec_a5d (w : SphereS2) : Euc 3 :=
  if 9 / 16 ≤ w.1 2 then doubleCapNorth w.1
  else southCapDisk (clamp01_a5d (32 * w.1 2 - 17) • azim2_a5d w.1)

private lemma capGVec_a5d_mem_sphere {w : SphereS2} (hw : 17 / 32 ≤ w.1 2) :
    capGVec_a5d w ∈ SphereS2 := by
  unfold capGVec_a5d; split_ifs with h9
  · exact doubleCapNorth_mem_sphere_of_ge h9
  · refine southCapDisk_mem_sphere ⟨clamp01_a5d (32 * w.1 2 - 17) • azim2_a5d w.1, ?_⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_a5d_nonneg _)]
    have h1 := clamp01_a5d_le_one (32 * w.1 2 - 17)
    have h2 : ‖azim2_a5d w.1‖ ≤ 1 := azim2_a5d_norm_le
    nlinarith [norm_nonneg (azim2_a5d w.1)]

private lemma capGVec_a5d_at_17_32 {w : SphereS2} (hw : w.1 2 = 17 / 32) :
    capGVec_a5d w = southPoleS2.1 := by
  unfold capGVec_a5d
  have hnot : ¬ (9 / 16 ≤ w.1 2) := by linarith
  rw [if_neg hnot, hw, show (32 * (17 / 32 : ℝ) - 17) = 0 by norm_num,
    clamp01_a5d_of_le_zero le_rfl, zero_smul]
  refine PiLp.ext fun i => ?_
  match i with
  | 0 => simp [southCapDisk, southPoleS2]
  | 1 => simp [southCapDisk, southPoleS2]
  | 2 => simp [southCapDisk, southPoleS2]

private lemma continuousOn_capGVec_a5d :
    ContinuousOn capGVec_a5d {w : SphereS2 | 17 / 32 ≤ w.1 2} := by
  have hz_c : Continuous (fun w : SphereS2 => w.1 2) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val
  let A : Set SphereS2 := {w | 17 / 32 ≤ w.1 2 ∧ w.1 2 ≤ 9 / 16}
  let B : Set SphereS2 := {w | 9 / 16 ≤ w.1 2}
  have hA : IsClosed A := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hB : IsClosed B := isClosed_le continuous_const hz_c
  have hcov : {w : SphereS2 | 17 / 32 ≤ w.1 2} = A ∪ B := by
    ext w; simp only [A, B, mem_union, mem_setOf_eq]; constructor
    · intro hw; rcases le_total (w.1 2) (9 / 16) with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr h
    · rintro (⟨hw, _⟩ | hw)
      · exact hw
      · linarith
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
  · have hA_sub : A ⊆ {w : SphereS2 | |w.1 2| ≤ 9 / 16} := fun w hw =>
      abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
    have hc : ContinuousOn (fun w : SphereS2 =>
        southCapDisk (clamp01_a5d (32 * w.1 2 - 17) • azim2_a5d w.1)) A :=
      continuous_southCapDisk_a5d.comp_continuousOn
        ((continuous_clamp01_a5d.comp ((continuous_const.mul hz_c).sub continuous_const)).continuousOn.smul
          (continuousOn_azim2_a5d.mono hA_sub))
    refine hc.congr fun w hw => ?_
    unfold capGVec_a5d; split_ifs with h9
    · have heq : w.1 2 = 9 / 16 := le_antisymm hw.2 h9
      dsimp only
      rw [doubleCapNorth_at_9_16 heq, heq, show (32 * (9 / 16 : ℝ) - 17) = 1 by norm_num,
        clamp01_a5d_of_one_le le_rfl, one_smul]
    · rfl
  · refine continuousOn_doubleCapNorth_ge.congr fun w hw => ?_
    unfold capGVec_a5d; exact if_pos hw

private def capLVec_a5d (w : SphereS2) : Euc 3 :=
  if 7 / 16 ≤ w.1 2 then northCapDiskL (clamp01_a5d (15 - 32 * w.1 2) • azim2_a5d w.1)
  else if -7 / 16 ≤ w.1 2 then doubleBeltMid w.1
  else southCapDiskL (clamp01_a5d (32 * w.1 2 + 15) • azim2_a5d w.1)

private lemma capLVec_a5d_mem_sphere {w : SphereS2} (hw : |w.1 2| ≤ 15 / 32) :
    capLVec_a5d w ∈ SphereS2 := by
  have hunit : ∀ s : ℝ, clamp01_a5d s • azim2_a5d w.1 ∈ ClosedD2 := fun s => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_a5d_nonneg _)]
    have h1 := clamp01_a5d_le_one s
    have h2 : ‖azim2_a5d w.1‖ ≤ 1 := azim2_a5d_norm_le
    nlinarith [norm_nonneg (azim2_a5d w.1)]
  unfold capLVec_a5d; split_ifs with h1 h2
  · exact northCapDiskL_mem_sphere ⟨_, hunit _⟩
  · exact doubleBeltMid_mem_sphere_of_le (abs_le.mpr ⟨by linarith, by linarith⟩)
  · exact southCapDiskL_mem_sphere ⟨_, hunit _⟩

private lemma capLVec_a5d_at_15_32 {w : SphereS2} (hw : w.1 2 = 15 / 32) :
    capLVec_a5d w = northPoleS2.1 := by
  unfold capLVec_a5d
  have hge : 7 / 16 ≤ w.1 2 := by linarith
  rw [if_pos hge, hw, show (15 - 32 * (15 / 32 : ℝ)) = 0 by norm_num,
    clamp01_a5d_of_le_zero le_rfl, zero_smul]
  refine PiLp.ext fun i => ?_
  match i with
  | 0 => simp [northCapDiskL, northPoleS2]
  | 1 => simp [northCapDiskL, northPoleS2]
  | 2 => simp [northCapDiskL, northPoleS2]

private lemma capLVec_a5d_at_neg_15_32 {w : SphereS2} (hw : w.1 2 = -15 / 32) :
    capLVec_a5d w = southPoleS2.1 := by
  unfold capLVec_a5d
  have h1 : ¬ (7 / 16 ≤ w.1 2) := by linarith
  have h2 : ¬ (-7 / 16 ≤ w.1 2) := by linarith
  rw [if_neg h1, if_neg h2, hw, show (32 * (-15 / 32 : ℝ) + 15) = 0 by norm_num,
    clamp01_a5d_of_le_zero le_rfl, zero_smul]
  refine PiLp.ext fun i => ?_
  match i with
  | 0 => simp [southCapDiskL, northCapDiskL, reflectZEuc3CLE, southPoleS2]
  | 1 => simp [southCapDiskL, northCapDiskL, reflectZEuc3CLE, southPoleS2]
  | 2 => simp [southCapDiskL, northCapDiskL, reflectZEuc3CLE, southPoleS2]

private lemma continuousOn_capLVec_a5d :
    ContinuousOn capLVec_a5d {w : SphereS2 | |w.1 2| ≤ 15 / 32} := by
  have hz_c : Continuous (fun w : SphereS2 => w.1 2) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp continuous_subtype_val
  let A : Set SphereS2 := {w | 7 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 15 / 32}
  let B : Set SphereS2 := {w | -7 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 7 / 16}
  let C : Set SphereS2 := {w | -15 / 32 ≤ w.1 2 ∧ w.1 2 ≤ -7 / 16}
  have hA : IsClosed A := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hB : IsClosed B := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hC : IsClosed C := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hcov : {w : SphereS2 | |w.1 2| ≤ 15 / 32} = A ∪ (B ∪ C) := by
    ext w; simp only [A, B, C, mem_union, mem_setOf_eq, abs_le]; constructor
    · rintro ⟨hlo, hhi⟩
      by_cases h1 : 7 / 16 ≤ w.1 2
      · exact Or.inl ⟨h1, hhi⟩
      · by_cases h2 : -7 / 16 ≤ w.1 2
        · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
        · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB hC) hA (hB.union hC)
  · have hA_sub : A ⊆ {w : SphereS2 | |w.1 2| ≤ 9 / 16} := fun w hw => by
      have hw' : 7 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 15 / 32 := hw
      show |w.1 2| ≤ 9 / 16
      exact abs_le.mpr ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
    have hc : ContinuousOn (fun w : SphereS2 =>
        northCapDiskL (clamp01_a5d (15 - 32 * w.1 2) • azim2_a5d w.1)) A :=
      continuous_northCapDiskL_a5d.comp_continuousOn
        ((continuous_clamp01_a5d.comp (continuous_const.sub (continuous_const.mul hz_c))).continuousOn.smul
          (continuousOn_azim2_a5d.mono hA_sub))
    refine hc.congr fun w hw => ?_
    unfold capLVec_a5d; exact ite_eq_left hw.1
  · have hB_sub : B ⊆ {w : SphereS2 | |w.1 2| ≤ 7 / 16} := fun w hw => by
      have hw' : -7 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 7 / 16 := hw
      exact abs_le.mpr ⟨by linarith [hw'.1], hw'.2⟩
    refine (continuousOn_doubleBeltMid_le.mono hB_sub).congr fun w hw => ?_
    unfold capLVec_a5d; split_ifs with h1 h2
    · have heq : w.1 2 = 7 / 16 := le_antisymm hw.2 h1
      dsimp only
      rw [doubleBeltMid_at_7_16 heq, heq, show (15 - 32 * (7 / 16 : ℝ)) = 1 by norm_num,
        clamp01_a5d_of_one_le le_rfl, one_smul]
    · rfl
    · exact False.elim (h2 hw.1)
  · have hC_sub : C ⊆ {w : SphereS2 | |w.1 2| ≤ 9 / 16} := fun w hw => by
      have hw' : -15 / 32 ≤ w.1 2 ∧ w.1 2 ≤ -7 / 16 := hw
      show |w.1 2| ≤ 9 / 16
      exact abs_le.mpr ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
    have hc : ContinuousOn (fun w : SphereS2 =>
        southCapDiskL (clamp01_a5d (32 * w.1 2 + 15) • azim2_a5d w.1)) C :=
      continuous_southCapDiskL_a5d.comp_continuousOn
        ((continuous_clamp01_a5d.comp ((continuous_const.mul hz_c).add continuous_const)).continuousOn.smul
          (continuousOn_azim2_a5d.mono hC_sub))
    refine hc.congr fun w hw => ?_
    unfold capLVec_a5d; split_ifs with h1 h2
    · linarith [hw.2]
    · have heq : w.1 2 = -7 / 16 := le_antisymm hw.2 h2
      dsimp only
      rw [doubleBeltMid_at_neg_7_16 heq, heq, show (32 * (-7 / 16 : ℝ) + 15) = 1 by norm_num,
        clamp01_a5d_of_one_le le_rfl, one_smul]
    · rfl

private lemma homotopy_trans_a5d {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H₁ H₂ : C(unitInterval × X, Y)) (hmatch : ∀ x, H₁ (1, x) = H₂ (0, x)) :
    ∃ H : C(unitInterval × X, Y), (∀ x, H (0, x) = H₁ (0, x)) ∧ (∀ x, H (1, x) = H₂ (1, x)) := by
  let f : unitInterval × X → Y := fun p =>
    if p.1.1 ≤ 1 / 2 then H₁ (⟨clamp01_a5d (2 * p.1.1), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩, p.2)
    else H₂ (⟨clamp01_a5d (2 * p.1.1 - 1), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩, p.2)
  have hf_cont : Continuous f := by
    let A : Set (unitInterval × X) := {p | p.1.1 ≤ 1 / 2}
    let B : Set (unitInterval × X) := {p | 1 / 2 ≤ p.1.1}
    have ht_c : Continuous (fun p : unitInterval × X => p.1.1) := continuous_subtype_val.comp continuous_fst
    have hA : IsClosed A := isClosed_le ht_c continuous_const
    have hB : IsClosed B := isClosed_le continuous_const ht_c
    have hcov : A ∪ B = Set.univ := by
      ext p; simp only [A, B, mem_union, mem_setOf_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · have h1 : Continuous (fun p : unitInterval × X =>
          H₁ (⟨clamp01_a5d (2 * p.1.1), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩, p.2)) :=
        H₁.continuous.comp ((Continuous.subtype_mk (continuous_clamp01_a5d.comp (continuous_const.mul ht_c)) _).prodMk continuous_snd)
      exact h1.continuousOn.congr fun p hp => if_pos hp
    · have h2 : Continuous (fun p : unitInterval × X =>
          H₂ (⟨clamp01_a5d (2 * p.1.1 - 1), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩, p.2)) :=
        H₂.continuous.comp ((Continuous.subtype_mk (continuous_clamp01_a5d.comp ((continuous_const.mul ht_c).sub continuous_const)) _).prodMk continuous_snd)
      refine h2.continuousOn.congr fun p hp => ?_
      dsimp only [f]; split_ifs with hle
      · have heq : p.1.1 = 1 / 2 := le_antisymm hle hp
        have ht1 : (⟨clamp01_a5d (2 * p.1.1), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩ : unitInterval) = 1 :=
          Subtype.ext (by change clamp01_a5d (2 * p.1.1) = 1; rw [heq, show (2 * (1 / 2 : ℝ)) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl])
        have ht2 : (⟨clamp01_a5d (2 * p.1.1 - 1), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩ : unitInterval) = 0 :=
          Subtype.ext (by change clamp01_a5d (2 * p.1.1 - 1) = 0; rw [heq, show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, clamp01_a5d_of_le_zero le_rfl])
        rw [ht1, ht2, hmatch p.2]
      · rfl
  refine ⟨⟨f, hf_cont⟩, fun x => ?_, fun x => ?_⟩
  · change f (0, x) = H₁ (0, x)
    dsimp only [f]
    have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    rw [if_pos h0]
    congr 1; exact Prod.ext (Subtype.ext (by change clamp01_a5d (2 * 0) = 0; rw [mul_zero, clamp01_a5d_of_le_zero le_rfl])) rfl
  · change f (1, x) = H₂ (1, x)
    dsimp only [f]
    have h1 : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
    rw [if_neg h1]
    congr 1; exact Prod.ext (Subtype.ext (by change clamp01_a5d (2 * 1 - 1) = 1; norm_num [clamp01_a5d])) rfl

private lemma nullhomotopy_ball_of_homotopy_const_a5d
    {M : Type*} [TopologicalSpace M] {f : SphereS2 → M} {m₀ : M}
    (H : C(unitInterval × SphereS2, M))
    (h0 : ∀ w : SphereS2, H (0, w) = f w)
    (h1 : ∀ w : SphereS2, H (1, w) = m₀) :
    ∃ B : C(Metric.closedBall (0 : Euc 3) 1, M),
      ∀ w : SphereS2, B ⟨w.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = f w := by
  let g : Metric.closedBall (0 : Euc 3) 1 → M := fun x =>
    if hx : ‖x.1‖ ≤ 1 / 2 then m₀
    else H (⟨clamp01_a5d (2 - 2 * ‖x.1‖), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩,
      ⟨unitVec3 x.1, unitVec3_mem_sphere fun hzero => hx (by rw [hzero, norm_zero]; norm_num)⟩)
  have hg_cont : Continuous g := by
    let A : Set (Metric.closedBall (0 : Euc 3) 1) := {x | ‖x.1‖ ≤ 1 / 2}
    let B : Set (Metric.closedBall (0 : Euc 3) 1) := {x | 1 / 2 ≤ ‖x.1‖}
    have hn_c : Continuous (fun x : Metric.closedBall (0 : Euc 3) 1 => ‖x.1‖) :=
      continuous_norm.comp continuous_subtype_val
    have hA : IsClosed A := isClosed_le hn_c continuous_const
    have hB : IsClosed B := isClosed_le continuous_const hn_c
    have hcov : A ∪ B = Set.univ := by
      ext x; simp only [A, B, mem_union, mem_setOf_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact continuousOn_const.congr fun x hx => dif_pos hx
    · rw [continuousOn_iff_continuous_domRestrict]
      have hne : ∀ x : B, x.1.1 ≠ 0 := fun x hzero => by
        have h : (1 / 2 : ℝ) ≤ ‖x.1.1‖ := x.2; rw [hzero, norm_zero] at h; linarith
      have ht_c : Continuous (fun x : B =>
          (⟨clamp01_a5d (2 - 2 * ‖x.1.1‖), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩ : unitInterval)) :=
        Continuous.subtype_mk (continuous_clamp01_a5d.comp
          (continuous_const.sub (continuous_const.mul (hn_c.comp continuous_subtype_val)))) _
      have hu_c : Continuous (fun x : B => (⟨unitVec3 x.1.1, unitVec3_mem_sphere (hne x)⟩ : SphereS2)) := by
        refine Continuous.subtype_mk ?_ _
        exact ((hn_c.comp continuous_subtype_val).inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul
          (continuous_subtype_val.comp continuous_subtype_val)
      have hB_eq : B.domRestrict g = fun x : B =>
          H (⟨clamp01_a5d (2 - 2 * ‖x.1.1‖), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩,
            ⟨unitVec3 x.1.1, unitVec3_mem_sphere (hne x)⟩) := by
        funext x; change g x.1 = _; dsimp only [g]
        split_ifs with hle
        · have heq : ‖x.1.1‖ = 1 / 2 := le_antisymm hle x.2
          have ht1 : (⟨clamp01_a5d (2 - 2 * ‖x.1.1‖), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩ : unitInterval) = 1 :=
            Subtype.ext (by change clamp01_a5d (2 - 2 * ‖x.1.1‖) = 1; rw [heq, show (2 - 2 * (1 / 2 : ℝ)) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl])
          rw [ht1, h1]
        · rfl
      rw [hB_eq]
      exact H.continuous.comp (ht_c.prodMk hu_c)
  refine ⟨⟨g, hg_cont⟩, fun w => ?_⟩
  change g ⟨w.1, _⟩ = f w
  have hw_n : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  dsimp only [g]
  have hnot : ¬ (‖w.1‖ ≤ 1 / 2) := by rw [hw_n]; norm_num
  rw [dite_eq_right hnot]
  have ht0 : (⟨clamp01_a5d (2 - 2 * ‖w.1‖), clamp01_a5d_nonneg _, clamp01_a5d_le_one _⟩ : unitInterval) = 0 :=
    Subtype.ext (by change clamp01_a5d (2 - 2 * ‖w.1‖) = 0; rw [hw_n, show (2 - 2 * (1 : ℝ)) = 0 by norm_num, clamp01_a5d_of_le_zero le_rfl])
  have huw : (⟨unitVec3 w.1, unitVec3_mem_sphere fun hzero => hnot (by rw [hzero, norm_zero]; norm_num)⟩ : SphereS2) = w :=
    Subtype.ext (unitVec3_of_mem_sphere w.2)
  rw [ht0, huw, h0 w]

private def scV_a5d (v : Euc 2) (hv : ‖v‖ ≤ 1) (c : ℝ) : ClosedD2 :=
  ⟨clamp01_a5d c • v, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_a5d_nonneg _)]
    have h1 := clamp01_a5d_le_one c; nlinarith [norm_nonneg v]⟩

private def scB3_a5d (c : ℝ) (s : SphereS2) : Metric.closedBall (0 : Euc 3) 1 :=
  ⟨clamp01_a5d c • s.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_a5d_nonneg _),
      mem_sphere_zero_iff_norm.mp s.2, mul_one]; exact clamp01_a5d_le_one c⟩

private lemma continuous_scV_a5d (v : Euc 2) (hv : ‖v‖ ≤ 1) : Continuous (scV_a5d v hv) :=
  Continuous.subtype_mk (continuous_clamp01_a5d.smul continuous_const) _

private lemma continuous_scB3_a5d : Continuous (fun q : ℝ × SphereS2 => scB3_a5d q.1 q.2) :=
  Continuous.subtype_mk ((continuous_clamp01_a5d.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)) _

private def stage1Fun_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (p : unitInterval × SphereS2) : M :=
  if 7 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 9 / 16 then
    N.ψ₁ ((1 - p.1.1) • neckModelMapZ (1 / 2) N.ε₁ (p.2.1, 0) +
      p.1.1 • pinchNeckModel_a5d (2 * (p.2.1 2 - 1 / 2)) (azim2_a5d p.2.1))
  else if -9 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -7 / 16 then
    N.ψ₂ ((1 - p.1.1) • neckModelMapZ (-1 / 2) N.ε₂ (p.2.1, 0) +
      p.1.1 • pinchNeckModel_a5d (2 * (p.2.1 2 + 1 / 2)) (azim2_a5d p.2.1))
  else N.toAnnularCInfFramedSphere.core p.2

private lemma D_core_eval_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂) :
    let D := N.toAnnularCInfFramedSphere
    let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
    let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ
    (∀ w : SphereS2, 7 / 16 ≤ w.1 2 → w.1 2 ≤ 9 / 16 →
      D.core w = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (w.1, 0))) ∧
    (∀ w : SphereS2, -9 / 16 ≤ w.1 2 → w.1 2 ≤ -7 / 16 →
      D.core w = N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (w.1, 0))) ∧
    (∀ w : SphereS2, (hw : 9 / 16 ≤ w.1 2) →
      D.core w = gPos.core ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere_of_ge hw⟩) ∧
    (∀ w : SphereS2, (hw : |w.1 2| ≤ 7 / 16) →
      D.core w = L.core ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere_of_le hw⟩) ∧
    (∀ w : SphereS2, (hw : w.1 2 ≤ -9 / 16) →
      D.core w = gNeg.core ⟨doubleCapSouth w.1,
        (reflectZSphereS2 ⟨doubleCapNorth (reflectZSphereS2 w).1,
          doubleCapNorth_mem_sphere_of_ge (by change 9 / 16 ≤ -w.1 2; linarith)⟩).2⟩) := by
  intro D gPos gNeg
  have hne_s : ∀ w : SphereS2, w.1 ≠ 0 := fun w h0 => by
    have hn := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hD_neck1 : ∀ w : SphereS2, 7 / 16 ≤ w.1 2 → w.1 2 ≤ 9 / 16 →
      D.core w = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (w.1, 0)) := fun w h1 h2 => by
    change N.extMapRaw (w.1, 0) = _
    have hEq := N.extMapRaw_eq_neck1 (p := (w.1, 0)) (hne_s w)
      (by rw [unitVec3_of_mem_sphere w.2]; linarith) (by rw [unitVec3_of_mem_sphere w.2]; linarith)
    rw [hEq, unitVec3_of_mem_sphere w.2]
  have hD_neck2 : ∀ w : SphereS2, -9 / 16 ≤ w.1 2 → w.1 2 ≤ -7 / 16 →
      D.core w = N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (w.1, 0)) := fun w h1 h2 => by
    change N.extMapRaw (w.1, 0) = _
    have hEq := N.extMapRaw_eq_neck2 (p := (w.1, 0)) (hne_s w)
      (by rw [unitVec3_of_mem_sphere w.2]; linarith) (by rw [unitVec3_of_mem_sphere w.2]; linarith)
    rw [hEq, unitVec3_of_mem_sphere w.2]
  have hD_ge9 : ∀ w : SphereS2, (hw : 9 / 16 ≤ w.1 2) →
      D.core w = gPos.core ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere_of_ge hw⟩ := fun w hw => by
    rcases lt_or_eq_of_le hw with hlt | heq
    · change N.extMapRaw (w.1, 0) = _
      have hEq := N.extMapRaw_eq_north (p := (w.1, 0)) (hne_s w) (by rw [unitVec3_of_mem_sphere w.2]; exact hlt)
      rw [hEq, unitVec3_of_mem_sphere w.2]
      exact gPos.extMap_eq ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere_of_ge hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    · rw [hD_neck1 w (by linarith) (by linarith), neckModelMapZ_core_at_pos_1_8 (by linarith)]
      have hcap := N.cap_gPos ⟨azim2_a5d w.1, mem_closedBall_zero_iff.mpr azim2_a5d_norm_le⟩
      rw [hcap]; congr 1; exact Subtype.ext (doubleCapNorth_at_9_16 heq.symm).symm
  have hD_mid7 : ∀ w : SphereS2, (hw : |w.1 2| ≤ 7 / 16) →
      D.core w = L.core ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere_of_le hw⟩ := fun w hw => by
    rcases lt_or_eq_of_le hw with hlt | heq
    · have hab := abs_lt.mp hlt
      change N.extMapRaw (w.1, 0) = _
      have hEq := N.extMapRaw_eq_mid (p := (w.1, 0)) (hne_s w)
        (by rw [unitVec3_of_mem_sphere w.2]; linarith [hab.1]) (by rw [unitVec3_of_mem_sphere w.2]; exact hab.2)
      rw [hEq, unitVec3_of_mem_sphere w.2]
      exact L.extMap_eq ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere_of_le hw⟩ ⟨0, mem_closedBall_self zero_le_one⟩
    · rcases eq_or_eq_neg_of_abs_eq heq with hp | hn
      · rw [hD_neck1 w (by linarith) (by linarith), neckModelMapZ_core_at_neg_1_8 (by linarith)]
        have hcap := N.cap_L_north ⟨azim2_a5d w.1, mem_closedBall_zero_iff.mpr azim2_a5d_norm_le⟩
        rw [hcap]; congr 1; exact Subtype.ext (doubleBeltMid_at_7_16 hp).symm
      · rw [hD_neck2 w (by linarith) (by linarith), neckModelMapZ_core_at_pos_1_8 (by linarith)]
        have hcap := N.cap_L_south ⟨azim2_a5d w.1, mem_closedBall_zero_iff.mpr azim2_a5d_norm_le⟩
        rw [hcap]; congr 1; exact Subtype.ext (doubleBeltMid_at_neg_7_16 (by linarith)).symm
  have hD_le9 : ∀ w : SphereS2, (hw : w.1 2 ≤ -9 / 16) →
      D.core w = gNeg.core ⟨doubleCapSouth w.1,
        (reflectZSphereS2 ⟨doubleCapNorth (reflectZSphereS2 w).1,
          doubleCapNorth_mem_sphere_of_ge (by change 9 / 16 ≤ -w.1 2; linarith)⟩).2⟩ := fun w hw => by
    rcases lt_or_eq_of_le hw with hlt | heq
    · change N.extMapRaw (w.1, 0) = _
      have hEq := N.extMapRaw_eq_south (p := (w.1, 0)) (hne_s w) (by rw [unitVec3_of_mem_sphere w.2]; exact hlt)
      rw [hEq, unitVec3_of_mem_sphere w.2]
      exact gNeg.extMap_eq ⟨doubleCapSouth w.1,
        (reflectZSphereS2 ⟨doubleCapNorth (reflectZSphereS2 w).1,
          doubleCapNorth_mem_sphere_of_ge (by change 9 / 16 ≤ -w.1 2; linarith)⟩).2⟩
        ⟨0, mem_closedBall_self zero_le_one⟩
    · rw [hD_neck2 w (by linarith) (by linarith), neckModelMapZ_core_at_neg_1_8 (by linarith)]
      have hcap := N.cap_gNeg ⟨azim2_a5d w.1, mem_closedBall_zero_iff.mpr azim2_a5d_norm_le⟩
      rw [hcap]; congr 1; exact Subtype.ext (doubleCapSouth_at_neg_9_16 heq).symm
  exact ⟨hD_neck1, hD_neck2, hD_ge9, hD_mid7, hD_le9⟩

set_option maxHeartbeats 400000 in
private lemma continuous_stage1Fun_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂) :
    Continuous (stage1Fun_a5d N) := by
  obtain ⟨hD_neck1, hD_neck2, _, _, _⟩ := D_core_eval_a5d N
  have hz_c : Continuous (fun p : unitInterval × SphereS2 => p.2.1 2) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
  have ht_c : Continuous (fun p : unitInterval × SphereS2 => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  let B1 : Set (unitInterval × SphereS2) := {p | 9 / 16 ≤ p.2.1 2}
  let B2 : Set (unitInterval × SphereS2) := {p | 7 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 9 / 16}
  let B3 : Set (unitInterval × SphereS2) := {p | -7 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 7 / 16}
  let B4 : Set (unitInterval × SphereS2) := {p | -9 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -7 / 16}
  let B5 : Set (unitInterval × SphereS2) := {p | p.2.1 2 ≤ -9 / 16}
  have hB1 : IsClosed B1 := isClosed_le continuous_const hz_c
  have hB2 : IsClosed B2 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hB3 : IsClosed B3 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hB4 : IsClosed B4 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hB5 : IsClosed B5 := isClosed_le hz_c continuous_const
  have hcov : B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ B5))) = Set.univ := by
    ext p; simp only [B1, B2, B3, B4, B5, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    by_cases h1 : 9 / 16 ≤ p.2.1 2
    · exact Or.inl h1
    · by_cases h2 : 7 / 16 ≤ p.2.1 2
      · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
      · by_cases h3 : -7 / 16 ≤ p.2.1 2
        · exact Or.inr (Or.inr (Or.inl ⟨h3, by linarith⟩))
        · by_cases h4 : -9 / 16 ≤ p.2.1 2
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by linarith⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
  have hnm_cont : ∀ (c ε : ℝ) (S : Set (unitInterval × SphereS2)),
      (∀ p ∈ S, |p.2.1 2| ≤ 9 / 16) →
      ContinuousOn (fun p : unitInterval × SphereS2 => neckModelMapZ c ε (p.2.1, 0)) S := fun c ε S hS => by
    intro p hp
    have hρ_pos : 0 < p.2.1 0 ^ 2 + p.2.1 1 ^ 2 := by
      have hsq : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 = 1 - p.2.1 2 ^ 2 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp p.2.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
      have hab := abs_le.mp (hS p hp); nlinarith [hab.1, hab.2]
    exact (ContinuousAt.comp (g := neckModelMapZ c ε) (f := fun q : unitInterval × SphereS2 => (q.2.1, (0 : Euc 2)))
      (contDiffAt_neckModelMapZ c ε hρ_pos).continuousAt
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const).continuousAt).continuousWithinAt
  have hpinch_at : ∀ {c ε : ℝ} {w : SphereS2} (_hpm : 2 * (w.1 2 - c) = 1 / 8 ∨ 2 * (w.1 2 - c) = -1 / 8),
      pinchNeckModel_a5d (2 * (w.1 2 - c)) (azim2_a5d w.1) = neckModelMapZ c ε (w.1, 0) := by
    intro c ε w hpm
    rcases hpm with hp | hn
    · rw [neckModelMapZ_core_at_pos_1_8 hp, hp]
      refine PiLp.ext fun i => ?_
      match i with
      | 0 => simp [pinchNeckModel_a5d, pinchRad_a5d]; norm_num
      | 1 => simp [pinchNeckModel_a5d, pinchRad_a5d]; norm_num
      | 2 => simp [pinchNeckModel_a5d]
      | 3 => simp [pinchNeckModel_a5d, pinchHeight_a5d]; norm_num
    · rw [neckModelMapZ_core_at_neg_1_8 hn, hn]
      refine PiLp.ext fun i => ?_
      match i with
      | 0 => simp [pinchNeckModel_a5d, pinchRad_a5d]; norm_num
      | 1 => simp [pinchNeckModel_a5d, pinchRad_a5d]; norm_num
      | 2 => simp [pinchNeckModel_a5d]
      | 3 => simp [pinchNeckModel_a5d, pinchHeight_a5d]; norm_num
  have hD_c : Continuous (fun p : unitInterval × SphereS2 => N.toAnnularCInfFramedSphere.core p.2) :=
    N.toAnnularCInfFramedSphere.core.continuous.comp continuous_snd
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_
    (ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB4 hB5) hB3 (hB4.union hB5))
    hB2 (hB3.union (hB4.union hB5))) hB1 (hB2.union (hB3.union (hB4.union hB5)))
  · refine hD_c.continuousOn.congr fun p hp => ?_
    have hp' : 9 / 16 ≤ p.2.1 2 := hp
    dsimp only [stage1Fun_a5d]; split_ifs with h1 h2
    · have heq : p.2.1 2 = 9 / 16 := le_antisymm h1.2 hp'
      rw [hD_neck1 p.2 h1.1 h1.2, hpinch_at (Or.inl (by linarith)), ← add_smul, sub_add_cancel, one_smul]
    · linarith [h2.2, hp']
    · rfl
  · have hB2_sub : ∀ p ∈ B2, |p.2.1 2| ≤ 9 / 16 := fun p hp => by
      have hp' : 7 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 9 / 16 := hp
      exact abs_le.mpr ⟨by linarith [hp'.1], hp'.2⟩
    have haz1 : ContinuousOn (fun p : unitInterval × SphereS2 => azim2_a5d p.2.1) B2 :=
      continuousOn_azim2_a5d.comp continuous_snd.continuousOn fun p hp => hB2_sub p hp
    have hpair1 : ContinuousOn (fun p : unitInterval × SphereS2 => (2 * (p.2.1 2 - 1 / 2), azim2_a5d p.2.1)) B2 :=
      (continuous_const.mul (hz_c.sub continuous_const)).continuousOn.prodMk haz1
    have hpinch1 : ContinuousOn (fun p : unitInterval × SphereS2 =>
        pinchNeckModel_a5d (2 * (p.2.1 2 - 1 / 2)) (azim2_a5d p.2.1)) B2 :=
      continuous_pinchNeckModel_a5d.comp_continuousOn (f := fun p : unitInterval × SphereS2 => (2 * (p.2.1 2 - 1 / 2), azim2_a5d p.2.1)) hpair1
    have hc2 : ContinuousOn (fun p : unitInterval × SphereS2 =>
        N.ψ₁ ((1 - p.1.1) • neckModelMapZ (1 / 2) N.ε₁ (p.2.1, 0) +
          p.1.1 • pinchNeckModel_a5d (2 * (p.2.1 2 - 1 / 2)) (azim2_a5d p.2.1))) B2 :=
      N.contMDiff_ψ₁.continuous.comp_continuousOn
        (((continuousOn_const.sub ht_c.continuousOn).smul (hnm_cont (1 / 2) N.ε₁ B2 hB2_sub)).add
          (ht_c.continuousOn.smul hpinch1))
    exact hc2.congr fun p hp => ite_eq_left hp
  · refine hD_c.continuousOn.congr fun p hp => ?_
    have hp' : -7 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 7 / 16 := hp
    dsimp only [stage1Fun_a5d]; split_ifs with h1 h2
    · have heq : p.2.1 2 = 7 / 16 := le_antisymm hp'.2 h1.1
      rw [hD_neck1 p.2 h1.1 h1.2, hpinch_at (c := 1 / 2) (ε := N.ε₁) (Or.inr (by linarith)), ← add_smul, sub_add_cancel, one_smul]
    · have heq : p.2.1 2 = -7 / 16 := le_antisymm h2.2 hp'.1
      have hplus : 2 * (p.2.1 2 + 1 / 2) = 2 * (p.2.1 2 - (-1 / 2)) := by ring
      rw [hD_neck2 p.2 h2.1 h2.2, hplus, hpinch_at (c := -1 / 2) (ε := N.ε₂) (Or.inl (by linarith)), ← add_smul, sub_add_cancel, one_smul]
    · rfl
  · have hB4_sub : ∀ p ∈ B4, |p.2.1 2| ≤ 9 / 16 := fun p hp => by
      have hp' : -9 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -7 / 16 := hp
      exact abs_le.mpr ⟨by linarith [hp'.1], by linarith [hp'.2]⟩
    have haz2 : ContinuousOn (fun p : unitInterval × SphereS2 => azim2_a5d p.2.1) B4 :=
      continuousOn_azim2_a5d.comp continuous_snd.continuousOn fun p hp => hB4_sub p hp
    have hpair2 : ContinuousOn (fun p : unitInterval × SphereS2 => (2 * (p.2.1 2 + 1 / 2), azim2_a5d p.2.1)) B4 :=
      (continuous_const.mul (hz_c.add continuous_const)).continuousOn.prodMk haz2
    have hpinch2 : ContinuousOn (fun p : unitInterval × SphereS2 =>
        pinchNeckModel_a5d (2 * (p.2.1 2 + 1 / 2)) (azim2_a5d p.2.1)) B4 :=
      continuous_pinchNeckModel_a5d.comp_continuousOn (f := fun p : unitInterval × SphereS2 => (2 * (p.2.1 2 + 1 / 2), azim2_a5d p.2.1)) hpair2
    have hc4 : ContinuousOn (fun p : unitInterval × SphereS2 =>
        N.ψ₂ ((1 - p.1.1) • neckModelMapZ (-1 / 2) N.ε₂ (p.2.1, 0) +
          p.1.1 • pinchNeckModel_a5d (2 * (p.2.1 2 + 1 / 2)) (azim2_a5d p.2.1))) B4 :=
      N.contMDiff_ψ₂.continuous.comp_continuousOn
        (((continuousOn_const.sub ht_c.continuousOn).smul (hnm_cont (-1 / 2) N.ε₂ B4 hB4_sub)).add
          (ht_c.continuousOn.smul hpinch2))
    refine hc4.congr fun p hp => ?_
    have hp' : -9 / 16 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -7 / 16 := hp
    dsimp only [stage1Fun_a5d]; rw [ite_eq_right (fun h1 => by linarith [h1.1, hp'.2]), ite_eq_left hp']
  · refine hD_c.continuousOn.congr fun p hp => ?_
    have hp' : p.2.1 2 ≤ -9 / 16 := hp
    dsimp only [stage1Fun_a5d]; split_ifs with h1 h2
    · linarith [h1.1, hp']
    · have heq : p.2.1 2 = -9 / 16 := le_antisymm hp' h2.1
      have hplus : 2 * (p.2.1 2 + 1 / 2) = 2 * (p.2.1 2 - (-1 / 2)) := by ring
      rw [hD_neck2 p.2 h2.1 h2.2, hplus, hpinch_at (c := -1 / 2) (ε := N.ε₂) (Or.inr (by linarith)), ← add_smul, sub_add_cancel, one_smul]
    · rfl

private lemma stage1Fun_a5d_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂) (w : SphereS2) :
    stage1Fun_a5d N (0, w) = N.toAnnularCInfFramedSphere.core w := by
  obtain ⟨hD_neck1, hD_neck2, _, _, _⟩ := D_core_eval_a5d N
  dsimp only [stage1Fun_a5d]
  split_ifs with h1 h2
  · change N.ψ₁ ((1 - (0 : ℝ)) • _ + (0 : ℝ) • _) = N.toAnnularCInfFramedSphere.core w
    rw [sub_zero, one_smul, zero_smul, add_zero, hD_neck1 w h1.1 h1.2]
  · change N.ψ₂ ((1 - (0 : ℝ)) • _ + (0 : ℝ) • _) = N.toAnnularCInfFramedSphere.core w
    rw [sub_zero, one_smul, zero_smul, add_zero, hD_neck2 w h2.1 h2.2]
  · rfl

private def neck1Path_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M)) (q : unitInterval × ℝ) : M :=
  let z := 2 * (q.2 - 1 / 2)
  if 1 / 48 ≤ z then G.framing (southPoleS2, scV_a5d v₁ (by linarith) (1 - q.1.1 * clamp01_a5d (24 * z - 1 / 2)))
  else if -1 / 48 ≤ z then N.ψ₁ (WithLp.toLp 2 ![0, 0, 0, -48 * z])
  else H_L (scB3_a5d (1 - q.1.1 * clamp01_a5d (-24 * z - 1 / 2)) northPoleS2)

private def neck2Path_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M)) (q : unitInterval × ℝ) : M :=
  let z := 2 * (q.2 + 1 / 2)
  if 1 / 48 ≤ z then H_L (scB3_a5d (1 - q.1.1 * clamp01_a5d (24 * z - 1 / 2)) southPoleS2)
  else if -1 / 48 ≤ z then N.ψ₂ (WithLp.toLp 2 ![0, 0, 0, -48 * z])
  else G.framing (southPoleS2, scV_a5d v₂ (by linarith) (1 - q.1.1 * clamp01_a5d (-24 * z - 1 / 2)))

private def stage2Fun_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M)) (p : unitInterval × SphereS2) : M :=
  if h1 : 17 / 32 ≤ p.2.1 2 then
    G.framing (⟨capGVec_a5d p.2, capGVec_a5d_mem_sphere h1⟩, scV_a5d v₁ (by linarith) (1 - p.1.1))
  else if h2 : 15 / 32 ≤ p.2.1 2 then neck1Path_a5d N H_L (p.1, p.2.1 2)
  else if h3 : -15 / 32 ≤ p.2.1 2 then
    H_L (scB3_a5d (1 - p.1.1) ⟨capLVec_a5d p.2, capLVec_a5d_mem_sphere (abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
  else if h4 : -17 / 32 ≤ p.2.1 2 then neck2Path_a5d N H_L (p.1, p.2.1 2)
  else
    G.framing (⟨capGVec_a5d (reflectZSphereS2 p.2),
      capGVec_a5d_mem_sphere (by change 17 / 32 ≤ -p.2.1 2; linarith)⟩, scV_a5d v₂ (by linarith) (1 - p.1.1))

private lemma pole_evals_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w) :
    N.ψ₁ (WithLp.toLp 2 ![0, 0, 0, -1]) = G.framing (southPoleS2, scV_a5d v₁ (by linarith) 1) ∧
    N.ψ₁ (WithLp.toLp 2 ![0, 0, 0, 1]) = H_L (scB3_a5d 1 northPoleS2) ∧
    N.ψ₂ (WithLp.toLp 2 ![0, 0, 0, -1]) = H_L (scB3_a5d 1 southPoleS2) ∧
    N.ψ₂ (WithLp.toLp 2 ![0, 0, 0, 1]) = G.framing (southPoleS2, scV_a5d v₂ (by linarith) 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := N.cap_gPos ⟨0, mem_closedBall_self zero_le_one⟩
    have h0 : (WithLp.toLp 2 ![(0 : Euc 2) 0, (0 : Euc 2) 1, 0, -1] : Euc4) = WithLp.toLp 2 ![0, 0, 0, -1] := rfl
    rw [h0] at h; rw [h]
    change G.framing (_, ⟨v₁ + r₀ • 0, _⟩) = G.framing (southPoleS2, scV_a5d v₁ (by linarith) 1)
    congr 1; refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · refine PiLp.ext fun i => match i with | 0 => by simp [southCapDisk, southPoleS2] | 1 => by simp [southCapDisk, southPoleS2] | 2 => by simp [southCapDisk, southPoleS2]
    · simp [scV_a5d, clamp01_a5d_of_one_le le_rfl]
  · have h := N.cap_L_north ⟨0, mem_closedBall_self zero_le_one⟩
    have h0 : (WithLp.toLp 2 ![(0 : Euc 2) 0, (0 : Euc 2) 1, 0, 1] : Euc4) = WithLp.toLp 2 ![0, 0, 0, 1] := rfl
    rw [h0] at h; rw [h]
    have hsc : scB3_a5d 1 northPoleS2 = ⟨northPoleS2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp northPoleS2.2))⟩ :=
      Subtype.ext (by simp [scB3_a5d, clamp01_a5d_of_one_le le_rfl])
    rw [hsc, hHL_bdy northPoleS2]; congr 1
    exact Subtype.ext (PiLp.ext fun i => match i with | 0 => by simp [northCapDiskL, northPoleS2] | 1 => by simp [northCapDiskL, northPoleS2] | 2 => by simp [northCapDiskL, northPoleS2])
  · have h := N.cap_L_south ⟨0, mem_closedBall_self zero_le_one⟩
    have h0 : (WithLp.toLp 2 ![(0 : Euc 2) 0, (0 : Euc 2) 1, 0, -1] : Euc4) = WithLp.toLp 2 ![0, 0, 0, -1] := rfl
    rw [h0] at h; rw [h]
    have hsc : scB3_a5d 1 southPoleS2 = ⟨southPoleS2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp southPoleS2.2))⟩ :=
      Subtype.ext (by simp [scB3_a5d, clamp01_a5d_of_one_le le_rfl])
    rw [hsc, hHL_bdy southPoleS2]; congr 1
    exact Subtype.ext (PiLp.ext fun i => match i with | 0 => by simp [southCapDiskL, northCapDiskL, reflectZEuc3CLE, southPoleS2] | 1 => by simp [southCapDiskL, northCapDiskL, reflectZEuc3CLE, southPoleS2] | 2 => by simp [southCapDiskL, northCapDiskL, reflectZEuc3CLE, southPoleS2])
  · have h := N.cap_gNeg ⟨0, mem_closedBall_self zero_le_one⟩
    have h0 : (WithLp.toLp 2 ![(0 : Euc 2) 0, (0 : Euc 2) 1, 0, 1] : Euc4) = WithLp.toLp 2 ![0, 0, 0, 1] := rfl
    rw [h0] at h; rw [h, AnnularCInfFramedSphere.reverseOrientZ_core]
    change G.framing (_, ⟨v₂ + r₀ • 0, _⟩) = G.framing (southPoleS2, scV_a5d v₂ (by linarith) 1)
    congr 1; refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · refine PiLp.ext fun i => match i with | 0 => by simp [reflectZSphereS2, reflectZEuc3CLE, southCapDisk, southPoleS2] | 1 => by simp [reflectZSphereS2, reflectZEuc3CLE, southCapDisk, southPoleS2] | 2 => by simp [reflectZSphereS2, reflectZEuc3CLE, southCapDisk, southPoleS2]
    · simp [scV_a5d, clamp01_a5d_of_one_le le_rfl]

private lemma continuous_neckPaths_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w) :
    Continuous (neck1Path_a5d N H_L) ∧ Continuous (neck2Path_a5d N H_L) := by
  obtain ⟨hψ1_neg1, hψ1_pos1, hψ2_neg1, hψ2_pos1⟩ := pole_evals_a5d N H_L hHL_bdy
  have hscV1_c := continuous_scV_a5d v₁ (by linarith)
  have hscV2_c := continuous_scV_a5d v₂ (by linarith)
  have hscB3_c := continuous_scB3_a5d
  constructor
  · have hz1 : Continuous (fun q : unitInterval × ℝ => 2 * (q.2 - 1 / 2)) :=
      continuous_const.mul (continuous_snd.sub continuous_const)
    have ht1 : Continuous (fun q : unitInterval × ℝ => q.1.1) := continuous_subtype_val.comp continuous_fst
    let A : Set (unitInterval × ℝ) := {q | 1 / 48 ≤ 2 * (q.2 - 1 / 2)}
    let B : Set (unitInterval × ℝ) := {q | -1 / 48 ≤ 2 * (q.2 - 1 / 2) ∧ 2 * (q.2 - 1 / 2) ≤ 1 / 48}
    let C : Set (unitInterval × ℝ) := {q | 2 * (q.2 - 1 / 2) ≤ -1 / 48}
    have hA : IsClosed A := isClosed_le continuous_const hz1
    have hB : IsClosed B := (isClosed_le continuous_const hz1).inter (isClosed_le hz1 continuous_const)
    have hC : IsClosed C := isClosed_le hz1 continuous_const
    have hcov : A ∪ (B ∪ C) = Set.univ := by
      ext q; simp only [A, B, C, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : 1 / 48 ≤ 2 * (q.2 - 1 / 2)
      · exact Or.inl h1
      · by_cases h2 : -1 / 48 ≤ 2 * (q.2 - 1 / 2)
        · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
        · exact Or.inr (Or.inr (by linarith))
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB hC) hA (hB.union hC)
    · have hc : Continuous (fun q : unitInterval × ℝ =>
          G.framing (southPoleS2, scV_a5d v₁ (by linarith) (1 - q.1.1 * clamp01_a5d (24 * (2 * (q.2 - 1 / 2)) - 1 / 2)))) :=
        G.framing.continuous.comp (continuous_const.prodMk (hscV1_c.comp (continuous_const.sub
          (ht1.mul (continuous_clamp01_a5d.comp ((continuous_const.mul hz1).sub continuous_const))))))
      exact hc.continuousOn.congr fun q hq => ite_eq_left hq
    · have hpi : Continuous (fun q : unitInterval × ℝ =>
          ![(0 : ℝ), 0, 0, -48 * (2 * (q.2 - 1 / 2))]) :=
        continuous_pi fun i => match i with
          | 0 => continuous_const | 1 => continuous_const | 2 => continuous_const
          | 3 => continuous_const.mul hz1
      have hc : Continuous (fun q : unitInterval × ℝ => N.ψ₁ (WithLp.toLp 2 ![0, 0, 0, -48 * (2 * (q.2 - 1 / 2))])) :=
        N.contMDiff_ψ₁.continuous.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hpi)
      refine hc.continuousOn.congr fun q hq => ?_
      have hq' : -1 / 48 ≤ 2 * (q.2 - 1 / 2) ∧ 2 * (q.2 - 1 / 2) ≤ 1 / 48 := hq
      dsimp only [neck1Path_a5d]; split_ifs with h1 h2
      · have heq : 2 * (q.2 - 1 / 2) = 1 / 48 := le_antisymm hq'.2 h1
        rw [heq, show (24 * (1 / 48 : ℝ) - 1 / 2) = 0 by norm_num, clamp01_a5d_of_le_zero le_rfl,
          mul_zero, sub_zero, show (-48 * (1 / 48 : ℝ)) = -1 by norm_num, hψ1_neg1]
      · rfl
      · exact False.elim (h2 hq'.1)
    · have hc : Continuous (fun q : unitInterval × ℝ =>
          H_L (scB3_a5d (1 - q.1.1 * clamp01_a5d (-24 * (2 * (q.2 - 1 / 2)) - 1 / 2)) northPoleS2)) :=
        H_L.continuous.comp (hscB3_c.comp ((continuous_const.sub
          (ht1.mul (continuous_clamp01_a5d.comp ((continuous_const.mul hz1).sub continuous_const)))).prodMk continuous_const))
      refine hc.continuousOn.congr fun q hq => ?_
      have hq' : 2 * (q.2 - 1 / 2) ≤ -1 / 48 := hq
      dsimp only [neck1Path_a5d]; split_ifs with h1 h2
      · linarith [hq']
      · have heq : 2 * (q.2 - 1 / 2) = -1 / 48 := le_antisymm hq' h2
        rw [heq, show (-24 * (-1 / 48 : ℝ) - 1 / 2) = 0 by norm_num, clamp01_a5d_of_le_zero le_rfl,
          mul_zero, sub_zero, show (-48 * (-1 / 48 : ℝ)) = 1 by norm_num, hψ1_pos1]
      · rfl
  · have hz2 : Continuous (fun q : unitInterval × ℝ => 2 * (q.2 + 1 / 2)) :=
      continuous_const.mul (continuous_snd.add continuous_const)
    have ht1 : Continuous (fun q : unitInterval × ℝ => q.1.1) := continuous_subtype_val.comp continuous_fst
    let A : Set (unitInterval × ℝ) := {q | 1 / 48 ≤ 2 * (q.2 + 1 / 2)}
    let B : Set (unitInterval × ℝ) := {q | -1 / 48 ≤ 2 * (q.2 + 1 / 2) ∧ 2 * (q.2 + 1 / 2) ≤ 1 / 48}
    let C : Set (unitInterval × ℝ) := {q | 2 * (q.2 + 1 / 2) ≤ -1 / 48}
    have hA : IsClosed A := isClosed_le continuous_const hz2
    have hB : IsClosed B := (isClosed_le continuous_const hz2).inter (isClosed_le hz2 continuous_const)
    have hC : IsClosed C := isClosed_le hz2 continuous_const
    have hcov : A ∪ (B ∪ C) = Set.univ := by
      ext q; simp only [A, B, C, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : 1 / 48 ≤ 2 * (q.2 + 1 / 2)
      · exact Or.inl h1
      · by_cases h2 : -1 / 48 ≤ 2 * (q.2 + 1 / 2)
        · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
        · exact Or.inr (Or.inr (by linarith))
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB hC) hA (hB.union hC)
    · have hc : Continuous (fun q : unitInterval × ℝ =>
          H_L (scB3_a5d (1 - q.1.1 * clamp01_a5d (24 * (2 * (q.2 + 1 / 2)) - 1 / 2)) southPoleS2)) :=
        H_L.continuous.comp (hscB3_c.comp ((continuous_const.sub
          (ht1.mul (continuous_clamp01_a5d.comp ((continuous_const.mul hz2).sub continuous_const)))).prodMk continuous_const))
      exact hc.continuousOn.congr fun q hq => ite_eq_left hq
    · have hpi : Continuous (fun q : unitInterval × ℝ =>
          ![(0 : ℝ), 0, 0, -48 * (2 * (q.2 + 1 / 2))]) :=
        continuous_pi fun i => match i with
          | 0 => continuous_const | 1 => continuous_const | 2 => continuous_const
          | 3 => continuous_const.mul hz2
      have hc : Continuous (fun q : unitInterval × ℝ => N.ψ₂ (WithLp.toLp 2 ![0, 0, 0, -48 * (2 * (q.2 + 1 / 2))])) :=
        N.contMDiff_ψ₂.continuous.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hpi)
      refine hc.continuousOn.congr fun q hq => ?_
      have hq' : -1 / 48 ≤ 2 * (q.2 + 1 / 2) ∧ 2 * (q.2 + 1 / 2) ≤ 1 / 48 := hq
      dsimp only [neck2Path_a5d]; split_ifs with h1 h2
      · have heq : 2 * (q.2 + 1 / 2) = 1 / 48 := le_antisymm hq'.2 h1
        rw [heq, show (24 * (1 / 48 : ℝ) - 1 / 2) = 0 by norm_num, clamp01_a5d_of_le_zero le_rfl,
          mul_zero, sub_zero, show (-48 * (1 / 48 : ℝ)) = -1 by norm_num, hψ2_neg1]
      · rfl
      · exact False.elim (h2 hq'.1)
    · have hc : Continuous (fun q : unitInterval × ℝ =>
          G.framing (southPoleS2, scV_a5d v₂ (by linarith) (1 - q.1.1 * clamp01_a5d (-24 * (2 * (q.2 + 1 / 2)) - 1 / 2)))) :=
        G.framing.continuous.comp (continuous_const.prodMk (hscV2_c.comp (continuous_const.sub
          (ht1.mul (continuous_clamp01_a5d.comp ((continuous_const.mul hz2).sub continuous_const))))))
      refine hc.continuousOn.congr fun q hq => ?_
      have hq' : 2 * (q.2 + 1 / 2) ≤ -1 / 48 := hq
      dsimp only [neck2Path_a5d]; split_ifs with h1 h2
      · linarith [hq']
      · have heq : 2 * (q.2 + 1 / 2) = -1 / 48 := le_antisymm hq' h2
        rw [heq, show (-24 * (-1 / 48 : ℝ) - 1 / 2) = 0 by norm_num, clamp01_a5d_of_le_zero le_rfl,
          mul_zero, sub_zero, show (-48 * (-1 / 48 : ℝ)) = 1 by norm_num, hψ2_pos1]
      · rfl

private lemma continuous_stage2Fun_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w) :
    Continuous (stage2Fun_a5d N H_L) := by
  obtain ⟨hneck1_cont, hneck2_cont⟩ := continuous_neckPaths_a5d N H_L hHL_bdy
  have hscV1_c := continuous_scV_a5d v₁ (by linarith)
  have hscV2_c := continuous_scV_a5d v₂ (by linarith)
  have hscB3_c := continuous_scB3_a5d
  have hz_c : Continuous (fun p : unitInterval × SphereS2 => p.2.1 2) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
  have ht_c : Continuous (fun p : unitInterval × SphereS2 => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  let B1 : Set (unitInterval × SphereS2) := {p | 17 / 32 ≤ p.2.1 2}
  let B2 : Set (unitInterval × SphereS2) := {p | 15 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 17 / 32}
  let B3 : Set (unitInterval × SphereS2) := {p | -15 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 15 / 32}
  let B4 : Set (unitInterval × SphereS2) := {p | -17 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -15 / 32}
  let B5 : Set (unitInterval × SphereS2) := {p | p.2.1 2 ≤ -17 / 32}
  have hB1 : IsClosed B1 := isClosed_le continuous_const hz_c
  have hB2 : IsClosed B2 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hB3 : IsClosed B3 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hB4 : IsClosed B4 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
  have hB5 : IsClosed B5 := isClosed_le hz_c continuous_const
  have hcov : B1 ∪ (B2 ∪ (B3 ∪ (B4 ∪ B5))) = Set.univ := by
    ext p; simp only [B1, B2, B3, B4, B5, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    by_cases h1 : 17 / 32 ≤ p.2.1 2
    · exact Or.inl h1
    · by_cases h2 : 15 / 32 ≤ p.2.1 2
      · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
      · by_cases h3 : -15 / 32 ≤ p.2.1 2
        · exact Or.inr (Or.inr (Or.inl ⟨h3, by linarith⟩))
        · by_cases h4 : -17 / 32 ≤ p.2.1 2
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by linarith⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_
    (ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB4 hB5) hB3 (hB4.union hB5))
    hB2 (hB3.union (hB4.union hB5))) hB1 (hB2.union (hB3.union (hB4.union hB5)))
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : B1.domRestrict (stage2Fun_a5d N H_L) = fun p : B1 =>
        G.framing (⟨capGVec_a5d p.1.2, capGVec_a5d_mem_sphere p.2⟩, scV_a5d v₁ (by linarith) (1 - p.1.1.1)) := by
      funext p; change stage2Fun_a5d N H_L p.1 = _; dsimp only [stage2Fun_a5d]
      rw [dite_eq_left (show 17 / 32 ≤ p.1.2.1 2 from p.2)]
    rw [hEq]
    have hcap : Continuous (fun p : B1 => (⟨capGVec_a5d p.1.2, capGVec_a5d_mem_sphere p.2⟩ : SphereS2)) :=
      Continuous.subtype_mk (continuousOn_capGVec_a5d.comp_continuous
        (continuous_snd.comp continuous_subtype_val) fun p => p.2) _
    exact G.framing.continuous.comp (hcap.prodMk (hscV1_c.comp (continuous_const.sub (ht_c.comp continuous_subtype_val))))
  · refine (hneck1_cont.comp (continuous_fst.prodMk hz_c)).continuousOn.congr fun p hp => ?_
    have hp' : 15 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 17 / 32 := hp
    dsimp only [stage2Fun_a5d, Function.comp_apply]
    by_cases h1 : 17 / 32 ≤ p.2.1 2
    · rw [dite_eq_left h1]
      have heq : p.2.1 2 = 17 / 32 := le_antisymm hp'.2 h1
      have hcap : (⟨capGVec_a5d p.2, capGVec_a5d_mem_sphere h1⟩ : SphereS2) = southPoleS2 :=
        Subtype.ext (capGVec_a5d_at_17_32 heq)
      rw [hcap]; dsimp only [neck1Path_a5d]; rw [heq, show (2 * ((17 / 32 : ℝ) - 1 / 2)) = 1 / 16 by norm_num,
        ite_eq_left (by norm_num), show (24 * (1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl, mul_one]
    · rw [dite_eq_right h1, dite_eq_left hp'.1]
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : B3.domRestrict (stage2Fun_a5d N H_L) = fun p : B3 =>
        H_L (scB3_a5d (1 - p.1.1.1) ⟨capLVec_a5d p.1.2, capLVec_a5d_mem_sphere (abs_le.mpr ⟨by linarith [p.2.1], p.2.2⟩)⟩) := by
      funext p
      have hp' : -15 / 32 ≤ p.1.2.1 2 ∧ p.1.2.1 2 ≤ 15 / 32 := p.2
      change stage2Fun_a5d N H_L p.1 = _; dsimp only [stage2Fun_a5d]
      rw [dite_eq_right (by linarith [hp'.2])]
      by_cases h2 : 15 / 32 ≤ p.1.2.1 2
      · rw [dite_eq_left h2]
        have heq : p.1.2.1 2 = 15 / 32 := le_antisymm hp'.2 h2
        have hcap : (⟨capLVec_a5d p.1.2, capLVec_a5d_mem_sphere (abs_le.mpr ⟨by linarith [hp'.1], hp'.2⟩)⟩ : SphereS2) = northPoleS2 :=
          Subtype.ext (capLVec_a5d_at_15_32 heq)
        rw [hcap]; dsimp only [neck1Path_a5d]; rw [heq, show (2 * ((15 / 32 : ℝ) - 1 / 2)) = -1 / 16 by norm_num,
          ite_eq_right (by norm_num), ite_eq_right (by norm_num),
          show (-24 * (-1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl, mul_one]
      · rw [dite_eq_right h2, dite_eq_left hp'.1]
    rw [hEq]
    have hcap : Continuous (fun p : B3 =>
        (⟨capLVec_a5d p.1.2, capLVec_a5d_mem_sphere (abs_le.mpr ⟨by linarith [p.2.1], p.2.2⟩)⟩ : SphereS2)) :=
      Continuous.subtype_mk (continuousOn_capLVec_a5d.comp_continuous
        (continuous_snd.comp continuous_subtype_val) fun p => by
          have hp' : -15 / 32 ≤ p.1.2.1 2 ∧ p.1.2.1 2 ≤ 15 / 32 := p.2
          exact abs_le.mpr ⟨by linarith [hp'.1], hp'.2⟩) _
    exact H_L.continuous.comp (hscB3_c.comp ((continuous_const.sub (ht_c.comp continuous_subtype_val)).prodMk hcap))
  · refine (hneck2_cont.comp (continuous_fst.prodMk hz_c)).continuousOn.congr fun p hp => ?_
    have hp' : -17 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ -15 / 32 := hp
    dsimp only [stage2Fun_a5d, Function.comp_apply]
    rw [dite_eq_right (by linarith [hp'.2]), dite_eq_right (by linarith [hp'.2])]
    by_cases h3 : -15 / 32 ≤ p.2.1 2
    · rw [dite_eq_left h3]
      have heq : p.2.1 2 = -15 / 32 := le_antisymm hp'.2 h3
      have hcap : (⟨capLVec_a5d p.2, capLVec_a5d_mem_sphere (abs_le.mpr ⟨by linarith, by linarith⟩)⟩ : SphereS2) = southPoleS2 :=
        Subtype.ext (capLVec_a5d_at_neg_15_32 heq)
      rw [hcap]; dsimp only [neck2Path_a5d]; rw [heq, show (2 * ((-15 / 32 : ℝ) + 1 / 2)) = 1 / 16 by norm_num,
        ite_eq_left (by norm_num), show (24 * (1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl, mul_one]
    · rw [dite_eq_right h3, dite_eq_left hp'.1]
  · rw [continuousOn_iff_continuous_domRestrict]
    have hEq : B5.domRestrict (stage2Fun_a5d N H_L) = fun p : B5 =>
        G.framing (⟨capGVec_a5d (reflectZSphereS2 p.1.2),
          capGVec_a5d_mem_sphere (by have hp' : p.1.2.1 2 ≤ -17 / 32 := p.2; change 17 / 32 ≤ -p.1.2.1 2; linarith)⟩,
          scV_a5d v₂ (by linarith) (1 - p.1.1.1)) := by
      funext p
      have hp' : p.1.2.1 2 ≤ -17 / 32 := p.2
      change stage2Fun_a5d N H_L p.1 = _; dsimp only [stage2Fun_a5d]; split_ifs with h1 h2 h3 h4
      · linarith [hp']
      · linarith [hp']
      · linarith [hp']
      · have heq : p.1.2.1 2 = -17 / 32 := le_antisymm hp' h4
        have hcap : (⟨capGVec_a5d (reflectZSphereS2 p.1.2),
            capGVec_a5d_mem_sphere (by change 17 / 32 ≤ -p.1.2.1 2; linarith)⟩ : SphereS2) = southPoleS2 :=
          Subtype.ext (capGVec_a5d_at_17_32 (by change -p.1.2.1 2 = 17 / 32; linarith))
        rw [hcap]; dsimp only [neck2Path_a5d]; rw [heq, show (2 * ((-17 / 32 : ℝ) + 1 / 2)) = -1 / 16 by norm_num,
          ite_eq_right (by norm_num), ite_eq_right (by norm_num),
          show (-24 * (-1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl, mul_one]
      · rfl
    rw [hEq]
    have hcap : Continuous (fun p : B5 =>
        (⟨capGVec_a5d (reflectZSphereS2 p.1.2),
          capGVec_a5d_mem_sphere (by have hp' : p.1.2.1 2 ≤ -17 / 32 := p.2; change 17 / 32 ≤ -p.1.2.1 2; linarith)⟩ : SphereS2)) :=
      Continuous.subtype_mk (continuousOn_capGVec_a5d.comp_continuous
        (reflectZSphereS2.continuous.comp (continuous_snd.comp continuous_subtype_val))
        fun p => by have hp' : p.1.2.1 2 ≤ -17 / 32 := p.2; change 17 / 32 ≤ -p.1.2.1 2; linarith) _
    exact G.framing.continuous.comp (hcap.prodMk (hscV2_c.comp (continuous_const.sub (ht_c.comp continuous_subtype_val))))

private lemma stage1_stage2_match_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w)
    (w : SphereS2) :
    stage1Fun_a5d N (1, w) = stage2Fun_a5d N H_L (0, w) := by
  obtain ⟨_, _, hD_ge9, hD_mid7, hD_le9⟩ := D_core_eval_a5d N
  obtain ⟨hψ1_neg1, hψ1_pos1, hψ2_neg1, hψ2_pos1⟩ := pole_evals_a5d N H_L hHL_bdy
  have hv₁_le : ‖v₁‖ ≤ 1 := by linarith
  have hv₂_le : ‖v₂‖ ≤ 1 := by linarith
  have hsc1 : scV_a5d v₁ hv₁_le (1 - (0 : ℝ)) = ⟨v₁ + r₀ • 0, by rw [smul_zero, add_zero]; exact mem_closedBall_zero_iff.mpr hv₁_le⟩ :=
    Subtype.ext (by simp [scV_a5d, clamp01_a5d_of_one_le le_rfl])
  have hsc2 : scV_a5d v₂ hv₂_le (1 - (0 : ℝ)) = ⟨v₂ + r₀ • 0, by rw [smul_zero, add_zero]; exact mem_closedBall_zero_iff.mpr hv₂_le⟩ :=
    Subtype.ext (by simp [scV_a5d, clamp01_a5d_of_one_le le_rfl])
  have hHL1 : ∀ s : SphereS2, H_L (scB3_a5d (1 - ((0 : unitInterval) : ℝ)) s) = L.core s := fun s => by
    have h : scB3_a5d (1 - ((0 : unitInterval) : ℝ)) s = ⟨s.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp s.2))⟩ :=
      Subtype.ext (by simp [scB3_a5d, clamp01_a5d_of_one_le le_rfl])
    rw [h, hHL_bdy s]
  dsimp only [stage1Fun_a5d, stage2Fun_a5d]
  change (if 7 / 16 ≤ w.1 2 ∧ w.1 2 ≤ 9 / 16 then
      N.ψ₁ ((1 - (1 : ℝ)) • _ + (1 : ℝ) • pinchNeckModel_a5d (2 * (w.1 2 - 1 / 2)) (azim2_a5d w.1))
    else if -9 / 16 ≤ w.1 2 ∧ w.1 2 ≤ -7 / 16 then
      N.ψ₂ ((1 - (1 : ℝ)) • _ + (1 : ℝ) • pinchNeckModel_a5d (2 * (w.1 2 + 1 / 2)) (azim2_a5d w.1))
    else N.toAnnularCInfFramedSphere.core w) = _
  simp only [sub_self, zero_smul, one_smul, zero_add]
  by_cases h9p : 9 / 16 < w.1 2
  · rw [ite_eq_right (fun h => by linarith [h.2]), ite_eq_right (fun h => by linarith [h.2]),
      dite_eq_left (by linarith), hD_ge9 w h9p.le]
    change G.framing (⟨doubleCapNorth w.1, _⟩, _) = G.framing (_, scV_a5d v₁ hv₁_le (1 - 0))
    rw [hsc1]; congr 1; exact Prod.ext (Subtype.ext (by simp [capGVec_a5d, h9p.le])) rfl
  · push Not at h9p
    by_cases h17p : 17 / 32 ≤ w.1 2
    · rw [ite_eq_left ⟨by linarith, h9p⟩, dite_eq_left h17p]
      have hz_ge : (1 / 16 : ℝ) ≤ 2 * (w.1 2 - 1 / 2) := by linarith
      have hz_le : 2 * (w.1 2 - 1 / 2) ≤ 1 / 8 := by linarith
      have hrad : pinchRad_a5d (2 * (w.1 2 - 1 / 2)) = clamp01_a5d (32 * w.1 2 - 17) := by
        unfold pinchRad_a5d; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith),
          clamp01_a5d_eq_self (by linarith) (by linarith)]; ring
      have hht : pinchHeight_a5d (2 * (w.1 2 - 1 / 2)) = -1 := by
        unfold pinchHeight_a5d; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      let u : ClosedD2 := ⟨clamp01_a5d (32 * w.1 2 - 17) • azim2_a5d w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_a5d_nonneg _)]
        have h1 := clamp01_a5d_le_one (32 * w.1 2 - 17); have h2 : ‖azim2_a5d w.1‖ ≤ 1 := azim2_a5d_norm_le
        nlinarith [norm_nonneg (azim2_a5d w.1)]⟩
      have hpm : pinchNeckModel_a5d (2 * (w.1 2 - 1 / 2)) (azim2_a5d w.1) = WithLp.toLp 2 ![u.1 0, u.1 1, 0, -1] := by
        refine PiLp.ext fun i => match i with
          | 0 => by dsimp only [pinchNeckModel_a5d, u]; rw [hrad]; simp
          | 1 => by dsimp only [pinchNeckModel_a5d, u]; rw [hrad]; simp
          | 2 => by simp [pinchNeckModel_a5d]
          | 3 => by dsimp only [pinchNeckModel_a5d]; rw [hht]; simp
      rw [hpm, N.cap_gPos u]
      change G.framing (⟨southCapDisk u.1, _⟩, _) = G.framing (_, scV_a5d v₁ hv₁_le (1 - 0))
      rw [hsc1]; congr 1; refine Prod.ext (Subtype.ext ?_) rfl
      change southCapDisk u.1 = capGVec_a5d w
      unfold capGVec_a5d; split_ifs with h9
      · have heq : w.1 2 = 9 / 16 := le_antisymm h9p h9
        rw [doubleCapNorth_at_9_16 heq]; congr 1
        dsimp only [u]; rw [heq, show (32 * (9 / 16 : ℝ) - 17) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl, one_smul]
      · rfl
    · push Not at h17p
      by_cases h15p : 15 / 32 ≤ w.1 2
      · rw [ite_eq_left ⟨by linarith, h9p⟩, dite_eq_right (not_le.mpr h17p), dite_eq_left h15p]
        have hrad : pinchRad_a5d (2 * (w.1 2 - 1 / 2)) = 0 := by
          unfold pinchRad_a5d; apply max_eq_left
          have hab : |2 * (w.1 2 - 1 / 2)| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        dsimp only [neck1Path_a5d]
        change N.ψ₁ (pinchNeckModel_a5d (2 * (w.1 2 - 1 / 2)) (azim2_a5d w.1)) =
          if 1 / 48 ≤ 2 * (w.1 2 - 1 / 2) then G.framing (southPoleS2, scV_a5d v₁ hv₁_le (1 - (0 : ℝ) * _))
          else if -1 / 48 ≤ 2 * (w.1 2 - 1 / 2) then N.ψ₁ (WithLp.toLp 2 ![0, 0, 0, -48 * (2 * (w.1 2 - 1 / 2))])
          else H_L (scB3_a5d (1 - (0 : ℝ) * _) northPoleS2)
        simp only [zero_mul, sub_zero]
        split_ifs with ha hb
        · have hht : pinchHeight_a5d (2 * (w.1 2 - 1 / 2)) = -1 := by
            unfold pinchHeight_a5d; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          rw [← hψ1_neg1]; congr 1; refine PiLp.ext fun i => match i with
            | 0 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
            | 1 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
            | 2 => by simp [pinchNeckModel_a5d]
            | 3 => by dsimp only [pinchNeckModel_a5d]; rw [hht]; simp
        · have hht : pinchHeight_a5d (2 * (w.1 2 - 1 / 2)) = -48 * (2 * (w.1 2 - 1 / 2)) := by
            unfold pinchHeight_a5d; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          congr 1; refine PiLp.ext fun i => match i with
            | 0 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
            | 1 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
            | 2 => by simp [pinchNeckModel_a5d]
            | 3 => by dsimp only [pinchNeckModel_a5d]; rw [hht]; simp
        · have hht : pinchHeight_a5d (2 * (w.1 2 - 1 / 2)) = 1 := by
            unfold pinchHeight_a5d; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
          rw [← hψ1_pos1]; congr 1; refine PiLp.ext fun i => match i with
            | 0 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
            | 1 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
            | 2 => by simp [pinchNeckModel_a5d]
            | 3 => by dsimp only [pinchNeckModel_a5d]; rw [hht]; simp
      · push Not at h15p
        by_cases h7p : 7 / 16 ≤ w.1 2
        · rw [ite_eq_left ⟨h7p, h9p⟩, dite_eq_right (not_le.mpr h17p), dite_eq_right (not_le.mpr h15p), dite_eq_left (by linarith)]
          rw [hHL1]
          have hrad : pinchRad_a5d (2 * (w.1 2 - 1 / 2)) = clamp01_a5d (15 - 32 * w.1 2) := by
            unfold pinchRad_a5d; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith),
              clamp01_a5d_eq_self (by linarith) (by linarith)]; ring
          have hht : pinchHeight_a5d (2 * (w.1 2 - 1 / 2)) = 1 := by
            unfold pinchHeight_a5d; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
          let u : ClosedD2 := ⟨clamp01_a5d (15 - 32 * w.1 2) • azim2_a5d w.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_a5d_nonneg _)]
            have h1 := clamp01_a5d_le_one (15 - 32 * w.1 2); have h2 : ‖azim2_a5d w.1‖ ≤ 1 := azim2_a5d_norm_le
            nlinarith [norm_nonneg (azim2_a5d w.1)]⟩
          have hpm : pinchNeckModel_a5d (2 * (w.1 2 - 1 / 2)) (azim2_a5d w.1) = WithLp.toLp 2 ![u.1 0, u.1 1, 0, 1] := by
            refine PiLp.ext fun i => match i with
              | 0 => by dsimp only [pinchNeckModel_a5d, u]; rw [hrad]; simp
              | 1 => by dsimp only [pinchNeckModel_a5d, u]; rw [hrad]; simp
              | 2 => by simp [pinchNeckModel_a5d]
              | 3 => by dsimp only [pinchNeckModel_a5d]; rw [hht]; simp
          rw [hpm, N.cap_L_north u]; congr 1
          exact Subtype.ext (by simp [capLVec_a5d, h7p, u])
        · push Not at h7p
          by_cases h7n : -7 / 16 < w.1 2
          · rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.2]),
              dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_left (by linarith),
              hHL1, hD_mid7 w (abs_le.mpr ⟨by linarith, by linarith⟩)]
            congr 1; exact Subtype.ext (by simp [capLVec_a5d, not_le.mpr h7p, h7n.le])
          · push Not at h7n
            by_cases h15n : -15 / 32 ≤ w.1 2
            · rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_left ⟨by linarith, h7n⟩,
                dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_left h15n, hHL1]
              have hrad : pinchRad_a5d (2 * (w.1 2 + 1 / 2)) = clamp01_a5d (32 * w.1 2 + 15) := by
                unfold pinchRad_a5d; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith),
                  clamp01_a5d_eq_self (by linarith) (by linarith)]; ring
              have hht : pinchHeight_a5d (2 * (w.1 2 + 1 / 2)) = -1 := by
                unfold pinchHeight_a5d; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
              let u : ClosedD2 := ⟨clamp01_a5d (32 * w.1 2 + 15) • azim2_a5d w.1, by
                rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_a5d_nonneg _)]
                have h1 := clamp01_a5d_le_one (32 * w.1 2 + 15); have h2 : ‖azim2_a5d w.1‖ ≤ 1 := azim2_a5d_norm_le
                nlinarith [norm_nonneg (azim2_a5d w.1)]⟩
              have hpm : pinchNeckModel_a5d (2 * (w.1 2 + 1 / 2)) (azim2_a5d w.1) = WithLp.toLp 2 ![u.1 0, u.1 1, 0, -1] := by
                refine PiLp.ext fun i => match i with
                  | 0 => by dsimp only [pinchNeckModel_a5d, u]; rw [hrad]; simp
                  | 1 => by dsimp only [pinchNeckModel_a5d, u]; rw [hrad]; simp
                  | 2 => by simp [pinchNeckModel_a5d]
                  | 3 => by dsimp only [pinchNeckModel_a5d]; rw [hht]; simp
              rw [hpm, N.cap_L_south u]; congr 1
              apply Subtype.ext; change southCapDiskL u.1 = capLVec_a5d w
              unfold capLVec_a5d; rw [ite_eq_right (not_le.mpr h7p)]
              split_ifs with hge
              · have heq : w.1 2 = -7 / 16 := le_antisymm h7n hge
                rw [doubleBeltMid_at_neg_7_16 heq]; congr 1
                dsimp only [u]; rw [heq, show (32 * (-7 / 16 : ℝ) + 15) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl, one_smul]
              · rfl
            · push Not at h15n
              by_cases h17n : -17 / 32 ≤ w.1 2
              · rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_left ⟨by linarith, by linarith⟩,
                  dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (not_le.mpr h15n), dite_eq_left h17n]
                have hrad : pinchRad_a5d (2 * (w.1 2 + 1 / 2)) = 0 := by
                  unfold pinchRad_a5d; apply max_eq_left
                  have hab : |2 * (w.1 2 + 1 / 2)| ≤ 1 / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
                  linarith
                dsimp only [neck2Path_a5d]
                change N.ψ₂ (pinchNeckModel_a5d (2 * (w.1 2 + 1 / 2)) (azim2_a5d w.1)) =
                  if 1 / 48 ≤ 2 * (w.1 2 + 1 / 2) then H_L (scB3_a5d (1 - (0 : ℝ) * _) southPoleS2)
                  else if -1 / 48 ≤ 2 * (w.1 2 + 1 / 2) then N.ψ₂ (WithLp.toLp 2 ![0, 0, 0, -48 * (2 * (w.1 2 + 1 / 2))])
                  else G.framing (southPoleS2, scV_a5d v₂ hv₂_le (1 - (0 : ℝ) * _))
                simp only [zero_mul, sub_zero]
                split_ifs with ha hb
                · have hht : pinchHeight_a5d (2 * (w.1 2 + 1 / 2)) = -1 := by
                    unfold pinchHeight_a5d; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
                  rw [← hψ2_neg1]; congr 1; refine PiLp.ext fun i => match i with
                    | 0 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
                    | 1 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
                    | 2 => by simp [pinchNeckModel_a5d]
                    | 3 => by dsimp only [pinchNeckModel_a5d]; rw [hht]; simp
                · have hht : pinchHeight_a5d (2 * (w.1 2 + 1 / 2)) = -48 * (2 * (w.1 2 + 1 / 2)) := by
                    unfold pinchHeight_a5d; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
                  congr 1; refine PiLp.ext fun i => match i with
                    | 0 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
                    | 1 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
                    | 2 => by simp [pinchNeckModel_a5d]
                    | 3 => by dsimp only [pinchNeckModel_a5d]; rw [hht]; simp
                · have hht : pinchHeight_a5d (2 * (w.1 2 + 1 / 2)) = 1 := by
                    unfold pinchHeight_a5d; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
                  rw [← hψ2_pos1]; congr 1; refine PiLp.ext fun i => match i with
                    | 0 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
                    | 1 => by dsimp only [pinchNeckModel_a5d]; rw [hrad]; simp
                    | 2 => by simp [pinchNeckModel_a5d]
                    | 3 => by dsimp only [pinchNeckModel_a5d]; rw [hht]; simp
              · push Not at h17n
                by_cases h9n : -9 / 16 ≤ w.1 2
                · rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_left ⟨h9n, by linarith⟩,
                    dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (not_le.mpr h17n)]
                  have hrad : pinchRad_a5d (2 * (w.1 2 + 1 / 2)) = clamp01_a5d (32 * (-w.1 2) - 17) := by
                    unfold pinchRad_a5d; rw [abs_of_nonpos (by linarith), max_eq_right (by linarith),
                      clamp01_a5d_eq_self (by linarith) (by linarith)]; ring
                  have hht : pinchHeight_a5d (2 * (w.1 2 + 1 / 2)) = 1 := by
                    unfold pinchHeight_a5d; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
                  let u : ClosedD2 := ⟨clamp01_a5d (32 * (-w.1 2) - 17) • azim2_a5d w.1, by
                    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (clamp01_a5d_nonneg _)]
                    have h1 := clamp01_a5d_le_one (32 * (-w.1 2) - 17); have h2 : ‖azim2_a5d w.1‖ ≤ 1 := azim2_a5d_norm_le
                    nlinarith [norm_nonneg (azim2_a5d w.1)]⟩
                  have hpm : pinchNeckModel_a5d (2 * (w.1 2 + 1 / 2)) (azim2_a5d w.1) = WithLp.toLp 2 ![u.1 0, u.1 1, 0, 1] := by
                    refine PiLp.ext fun i => match i with
                      | 0 => by dsimp only [pinchNeckModel_a5d, u]; rw [hrad]; simp
                      | 1 => by dsimp only [pinchNeckModel_a5d, u]; rw [hrad]; simp
                      | 2 => by simp [pinchNeckModel_a5d]
                      | 3 => by dsimp only [pinchNeckModel_a5d]; rw [hht]; simp
                  rw [hpm, N.cap_gNeg u, AnnularCInfFramedSphere.reverseOrientZ_core]
                  change G.framing (_, _) = G.framing (_, scV_a5d v₂ hv₂_le (1 - 0))
                  rw [hsc2]; congr 1; refine Prod.ext (Subtype.ext ?_) rfl
                  have hinv : ∀ x : Euc 3, reflectZEuc3CLE (reflectZEuc3CLE x) = x := fun x =>
                    PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => by simp [reflectZEuc3CLE]
                  change reflectZEuc3CLE (reflectZEuc3CLE (southCapDisk u.1)) = capGVec_a5d (reflectZSphereS2 w)
                  rw [hinv]; unfold capGVec_a5d; split_ifs with h9r
                  · have heq : (reflectZSphereS2 w).1 2 = 9 / 16 := le_antisymm (by change -w.1 2 ≤ 9 / 16; linarith) h9r
                    rw [doubleCapNorth_at_9_16 heq]; congr 1
                    have hw9 : -w.1 2 = 9 / 16 := heq
                    dsimp only [u]; rw [hw9, show (32 * (9 / 16 : ℝ) - 17) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl, one_smul]
                    exact (azim2_a5d_reflectZ w.1).symm
                  · rfl
                · push Not at h9n
                  rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_right (fun h => by linarith [h.1]),
                    dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right (not_le.mpr h17n),
                    hD_le9 w h9n.le, AnnularCInfFramedSphere.reverseOrientZ_core]
                  change G.framing (_, _) = G.framing (_, scV_a5d v₂ hv₂_le (1 - 0))
                  rw [hsc2]; congr 1; refine Prod.ext (Subtype.ext ?_) rfl
                  have hinv : ∀ x : Euc 3, reflectZEuc3CLE (reflectZEuc3CLE x) = x := fun x =>
                    PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => by simp [reflectZEuc3CLE]
                  change reflectZEuc3CLE (doubleCapSouth w.1) = capGVec_a5d (reflectZSphereS2 w)
                  unfold doubleCapSouth capGVec_a5d
                  rw [hinv, ite_eq_left (by change 9 / 16 ≤ -w.1 2; linarith)]; rfl

private def mirrorFoldStart_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) (w : SphereS2) : M :=
  if h1 : 17 / 32 ≤ w.1 2 then G.core ⟨capGVec_a5d w, capGVec_a5d_mem_sphere h1⟩
  else if h2 : -17 / 32 ≤ w.1 2 then G.core southPoleS2
  else G.core ⟨capGVec_a5d (reflectZSphereS2 w),
    capGVec_a5d_mem_sphere (by change 17 / 32 ≤ -w.1 2; linarith)⟩

private lemma doubleTubed_stage3a_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ D_loop : C(ClosedD2, M), ∀ z : BoundaryS1, D_loop (boundaryS1ToD2 z) = γ z) :
    ∃ H3a : C(unitInterval × SphereS2, M),
      (∀ w : SphereS2, H3a (0, w) = stage2Fun_a5d N H_L (1, w)) ∧
      (∀ w : SphereS2, H3a (1, w) = mirrorFoldStart_a5d G w) := by
  obtain ⟨hneck1_cont, hneck2_cont⟩ := continuous_neckPaths_a5d N H_L hHL_bdy
  have hz_c : Continuous (fun p : unitInterval × SphereS2 => p.2.1 2) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
  let β : ℝ → M := fun z =>
    if 15 / 32 ≤ z then neck1Path_a5d N H_L (1, z)
    else if -15 / 32 ≤ z then H_L ⟨0, mem_closedBall_self zero_le_one⟩
    else neck2Path_a5d N H_L (1, z)
  have hβ_cont : Continuous β := by
    let A : Set ℝ := {z | 15 / 32 ≤ z}
    let B : Set ℝ := {z | -15 / 32 ≤ z ∧ z ≤ 15 / 32}
    let C : Set ℝ := {z | z ≤ -15 / 32}
    have hA : IsClosed A := isClosed_Ici
    have hB : IsClosed B := isClosed_Icc
    have hC : IsClosed C := isClosed_Iic
    have hcov : A ∪ (B ∪ C) = Set.univ := by
      ext z; simp only [A, B, C, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : 15 / 32 ≤ z
      · exact Or.inl h1
      · by_cases h2 : -15 / 32 ≤ z
        · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
        · exact Or.inr (Or.inr (by linarith))
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB hC) hA (hB.union hC)
    · exact (hneck1_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.congr fun z hz => ite_eq_left hz
    · refine (continuousOn_const (c := H_L ⟨0, mem_closedBall_self zero_le_one⟩)).congr fun z hz => ?_
      have hz' : -15 / 32 ≤ z ∧ z ≤ 15 / 32 := hz
      dsimp only [β]; split_ifs with h1 h2
      · have heq : z = 15 / 32 := le_antisymm hz'.2 h1
        dsimp only [neck1Path_a5d]; rw [heq, show (2 * ((15 / 32 : ℝ) - 1 / 2)) = -1 / 16 by norm_num,
          ite_eq_right (by norm_num), ite_eq_right (by norm_num),
          show (-24 * (-1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl]
        congr 1; exact Subtype.ext (by change clamp01_a5d (1 - (1 : ℝ) * 1) • northPoleS2.1 = 0; rw [mul_one, sub_self, clamp01_a5d_of_le_zero le_rfl, zero_smul])
      · rfl
      · exact False.elim (h2 hz'.1)
    · refine (hneck2_cont.comp ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)).continuousOn.congr fun z hz => ?_
      have hz' : z ≤ -15 / 32 := hz
      dsimp only [β]; split_ifs with h1 h2
      · linarith [hz']
      · have heq : z = -15 / 32 := le_antisymm hz' h2
        dsimp only [Function.comp_apply, id, neck2Path_a5d]; rw [heq, show (2 * ((-15 / 32 : ℝ) + 1 / 2)) = 1 / 16 by norm_num,
          ite_eq_left (by norm_num), show (24 * (1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl]
        congr 1; exact Subtype.ext (by change (0 : Euc 3) = clamp01_a5d (1 - (1 : ℝ) * 1) • southPoleS2.1; rw [mul_one, sub_self, clamp01_a5d_of_le_zero le_rfl, zero_smul])
      · rfl
  have hβ_pos : β (17 / 32) = G.core southPoleS2 := by
    dsimp only [β]; rw [ite_eq_left (by norm_num)]; dsimp only [neck1Path_a5d]
    rw [show (2 * ((17 / 32 : ℝ) - 1 / 2)) = 1 / 16 by norm_num, ite_eq_left (by norm_num),
      show (24 * (1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl]
    change G.framing (southPoleS2, scV_a5d v₁ (by linarith) (1 - (1 : ℝ) * 1)) = G.framing (southPoleS2, ⟨0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp [scV_a5d, clamp01_a5d_of_le_zero le_rfl]))
  have hβ_neg : β (-17 / 32) = G.core southPoleS2 := by
    dsimp only [β]; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]; dsimp only [neck2Path_a5d]
    rw [show (2 * ((-17 / 32 : ℝ) + 1 / 2)) = -1 / 16 by norm_num, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      show (-24 * (-1 / 16 : ℝ) - 1 / 2) = 1 by norm_num, clamp01_a5d_of_one_le le_rfl]
    change G.framing (southPoleS2, scV_a5d v₂ (by linarith) (1 - (1 : ℝ) * 1)) = G.framing (southPoleS2, ⟨0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp [scV_a5d, clamp01_a5d_of_le_zero le_rfl]))
  let γ_fun : BoundaryS1 → M := fun z =>
    if 0 ≤ z.1 1 then β ((17 / 32) * z.1 0) else G.core southPoleS2
  have hγ_cont : Continuous γ_fun := by
    have hz1 : Continuous (fun z : BoundaryS1 => z.1 1) :=
      (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_subtype_val
    have hz0 : Continuous (fun z : BoundaryS1 => z.1 0) :=
      (PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_subtype_val
    let A : Set BoundaryS1 := {z | 0 ≤ z.1 1}
    let B : Set BoundaryS1 := {z | z.1 1 ≤ 0}
    have hA : IsClosed A := isClosed_le continuous_const hz1
    have hB : IsClosed B := isClosed_le hz1 continuous_const
    have hcov : A ∪ B = Set.univ := by
      ext z; simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact (hβ_cont.comp (continuous_const.mul hz0)).continuousOn.congr fun z hz => ite_eq_left hz
    · refine (continuousOn_const (c := G.core southPoleS2)).congr fun z hz => ?_
      have hz' : z.1 1 ≤ 0 := hz
      dsimp only [γ_fun]; split_ifs with hpos
      · have hy0 : z.1 1 = 0 := le_antisymm hz' hpos
        have hxsq : z.1 0 ^ 2 = 1 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp z.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
          simp only [Real.norm_eq_abs, sq_abs, one_pow, hy0] at h; linarith
        rcases sq_eq_one_iff.mp hxsq with hx1 | hxm1
        · rw [hx1, mul_one, hβ_pos]
        · rw [hxm1, show (17 / 32 : ℝ) * -1 = -17 / 32 by norm_num, hβ_neg]
      · rfl
  obtain ⟨D_loop, hD_loop⟩ := hfill_M ⟨γ_fun, hγ_cont⟩
  let loopPt : unitInterval × ℝ → ClosedD2 := fun q =>
    let u := max (-1) (min 1 ((32 / 17 : ℝ) * q.2))
    ⟨WithLp.toLp 2 ![u, (1 - 2 * q.1.1) * Real.sqrt (1 - u ^ 2)], by
      have hu1 : -1 ≤ u := le_max_left _ _
      have hu2 : u ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
      have hsq : u ^ 2 + ((1 - 2 * q.1.1) * Real.sqrt (1 - u ^ 2)) ^ 2 ≤ 1 := by
        have h2t : (1 - 2 * q.1.1) ^ 2 ≤ 1 := by nlinarith [q.1.2.1, q.1.2.2]
        calc u ^ 2 + ((1 - 2 * q.1.1) * Real.sqrt (1 - u ^ 2)) ^ 2
            = u ^ 2 + (1 - 2 * q.1.1) ^ 2 * Real.sqrt (1 - u ^ 2) ^ 2 := by ring
          _ = u ^ 2 + (1 - 2 * q.1.1) ^ 2 * (1 - u ^ 2) := by rw [Real.sq_sqrt h1u]
          _ ≤ u ^ 2 + 1 * (1 - u ^ 2) := by nlinarith
          _ = 1 := by ring
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_le_one.mpr hsq⟩
  have hloopPt_cont : Continuous loopPt := by
    have hu_c : Continuous (fun q : unitInterval × ℝ => max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * q.2))) :=
      continuous_const.max (continuous_const.min (continuous_const.mul continuous_snd))
    have ht1 : Continuous (fun q : unitInterval × ℝ => q.1.1) := continuous_subtype_val.comp continuous_fst
    have hpi : Continuous (fun q : unitInterval × ℝ =>
        ![max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * q.2)),
          (1 - 2 * q.1.1) * Real.sqrt (1 - (max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * q.2))) ^ 2)]) :=
      continuous_pi fun i => match i with
        | 0 => hu_c
        | 1 => (continuous_const.sub (continuous_const.mul ht1)).mul
            (Real.continuous_sqrt.comp (continuous_const.sub (hu_c.pow 2)))
    exact Continuous.subtype_mk ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp hpi) _
  have hloop_ends : ∀ (t : unitInterval) (s : ℝ), s = 17 / 32 ∨ s = -17 / 32 →
      D_loop (loopPt (t, s)) = G.core southPoleS2 := fun t s hs => by
    rcases hs with rfl | rfl
    · let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
      have hEq : loopPt (t, 17 / 32) = boundaryS1ToD2 z1 := Subtype.ext (PiLp.ext fun i => match i with
        | 0 => by simp [loopPt, boundaryS1ToD2, z1]
        | 1 => by simp [loopPt, boundaryS1ToD2, z1])
      rw [hEq, hD_loop z1]; change γ_fun z1 = G.core southPoleS2
      simp [γ_fun, z1, hβ_pos]
    · let zm1 : BoundaryS1 := ⟨WithLp.toLp 2 ![-1, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
      have hEq : loopPt (t, -17 / 32) = boundaryS1ToD2 zm1 := Subtype.ext (PiLp.ext fun i => match i with
        | 0 => by simp [loopPt, boundaryS1ToD2, zm1]
        | 1 => by simp [loopPt, boundaryS1ToD2, zm1])
      rw [hEq, hD_loop zm1]; change γ_fun zm1 = G.core southPoleS2
      simp [γ_fun, zm1, show (17 / 32 : ℝ) * -1 = -17 / 32 by norm_num, hβ_neg]
  let f3a : unitInterval × SphereS2 → M := fun p =>
    if h1 : 17 / 32 ≤ p.2.1 2 then G.core ⟨capGVec_a5d p.2, capGVec_a5d_mem_sphere h1⟩
    else if h2 : -17 / 32 ≤ p.2.1 2 then D_loop (loopPt (p.1, p.2.1 2))
    else G.core ⟨capGVec_a5d (reflectZSphereS2 p.2),
      capGVec_a5d_mem_sphere (by change 17 / 32 ≤ -p.2.1 2; linarith)⟩
  have hf3a_cont : Continuous f3a := by
    let B1 : Set (unitInterval × SphereS2) := {p | 17 / 32 ≤ p.2.1 2}
    let B2 : Set (unitInterval × SphereS2) := {p | -17 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 17 / 32}
    let B3 : Set (unitInterval × SphereS2) := {p | p.2.1 2 ≤ -17 / 32}
    have hB1 : IsClosed B1 := isClosed_le continuous_const hz_c
    have hB2 : IsClosed B2 := (isClosed_le continuous_const hz_c).inter (isClosed_le hz_c continuous_const)
    have hB3 : IsClosed B3 := isClosed_le hz_c continuous_const
    have hcov : B1 ∪ (B2 ∪ B3) = Set.univ := by
      ext p; simp only [B1, B2, B3, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : 17 / 32 ≤ p.2.1 2
      · exact Or.inl h1
      · by_cases h2 : -17 / 32 ≤ p.2.1 2
        · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
        · exact Or.inr (Or.inr (by linarith))
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hB2 hB3) hB1 (hB2.union hB3)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : B1.domRestrict f3a = fun p : B1 => G.core ⟨capGVec_a5d p.1.2, capGVec_a5d_mem_sphere p.2⟩ := by
        funext p; change f3a p.1 = _; dsimp only [f3a]; rw [dite_eq_left (show 17 / 32 ≤ p.1.2.1 2 from p.2)]
      rw [hEq]
      exact G.core.continuous.comp (Continuous.subtype_mk
        (continuousOn_capGVec_a5d.comp_continuous (continuous_snd.comp continuous_subtype_val) fun p => p.2) _)
    · refine (D_loop.continuous.comp (hloopPt_cont.comp (continuous_fst.prodMk hz_c))).continuousOn.congr fun p hp => ?_
      have hp' : -17 / 32 ≤ p.2.1 2 ∧ p.2.1 2 ≤ 17 / 32 := hp
      dsimp only [f3a, Function.comp_apply]; split_ifs with h1 h2
      · have heq : p.2.1 2 = 17 / 32 := le_antisymm hp'.2 h1
        rw [hloop_ends p.1 (p.2.1 2) (Or.inl heq)]; congr 1; exact Subtype.ext (capGVec_a5d_at_17_32 heq)
      · rfl
      · exact False.elim (h2 hp'.1)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : B3.domRestrict f3a = fun p : B3 =>
          G.core ⟨capGVec_a5d (reflectZSphereS2 p.1.2),
            capGVec_a5d_mem_sphere (by have hp' : p.1.2.1 2 ≤ -17 / 32 := p.2; change 17 / 32 ≤ -p.1.2.1 2; linarith)⟩ := by
        funext p
        have hp' : p.1.2.1 2 ≤ -17 / 32 := p.2
        change f3a p.1 = _; dsimp only [f3a]; split_ifs with h1 h2
        · linarith [hp']
        · have heq : p.1.2.1 2 = -17 / 32 := le_antisymm hp' h2
          rw [hloop_ends p.1.1 (p.1.2.1 2) (Or.inr heq)]; congr 1
          exact (Subtype.ext (capGVec_a5d_at_17_32 (by change -p.1.2.1 2 = 17 / 32; linarith))).symm
        · rfl
      rw [hEq]
      exact G.core.continuous.comp (Continuous.subtype_mk
        (continuousOn_capGVec_a5d.comp_continuous (reflectZSphereS2.continuous.comp (continuous_snd.comp continuous_subtype_val))
          fun p => by have hp' : p.1.2.1 2 ≤ -17 / 32 := p.2; change 17 / 32 ≤ -p.1.2.1 2; linarith) _)
  refine ⟨⟨f3a, hf3a_cont⟩, fun w => ?_, fun w => ?_⟩
  · change f3a (0, w) = stage2Fun_a5d N H_L (1, w)
    have hsc10 : scV_a5d v₁ (by linarith) (1 - (1 : ℝ)) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
      Subtype.ext (by simp [scV_a5d, clamp01_a5d_of_le_zero le_rfl])
    have hsc20 : scV_a5d v₂ (by linarith) (1 - (1 : ℝ)) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
      Subtype.ext (by simp [scV_a5d, clamp01_a5d_of_le_zero le_rfl])
    have hsc30 : ∀ s : SphereS2, scB3_a5d (1 - (1 : ℝ)) s = ⟨0, mem_closedBall_self zero_le_one⟩ := fun s =>
      Subtype.ext (by simp [scB3_a5d, clamp01_a5d_of_le_zero le_rfl])
    dsimp only [f3a, stage2Fun_a5d]
    by_cases h1 : 17 / 32 ≤ w.1 2
    · rw [dite_eq_left h1, dite_eq_left h1]
      exact (congrArg (fun v => G.framing (⟨capGVec_a5d w, capGVec_a5d_mem_sphere h1⟩, v)) hsc10).symm
    · by_cases h4 : -17 / 32 ≤ w.1 2
      · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_left h4]
        have hu_eq : max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * w.1 2)) = (32 / 17 : ℝ) * w.1 2 := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have h1u : 0 ≤ 1 - ((32 / 17 : ℝ) * w.1 2) ^ 2 := by nlinarith
        let z0 : BoundaryS1 := ⟨WithLp.toLp 2 ![(32 / 17 : ℝ) * w.1 2, Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2)], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          rw [Real.sq_sqrt h1u, add_sub_cancel, Real.sqrt_one]⟩
        have hpt_eq : loopPt (0, w.1 2) = boundaryS1ToD2 z0 := Subtype.ext (PiLp.ext fun i => match i with
          | 0 => by simp [loopPt, boundaryS1ToD2, z0, hu_eq]
          | 1 => by simp [loopPt, boundaryS1ToD2, z0, hu_eq])
        rw [hpt_eq, hD_loop z0]
        have hγ0 : γ_fun z0 = β (w.1 2) := by
          dsimp only [γ_fun]
          have hz0_nn : 0 ≤ z0.1 1 := Real.sqrt_nonneg _
          rw [ite_eq_left hz0_nn]
          congr 1; simp [z0]; ring
        change γ_fun z0 = _; rw [hγ0]
        dsimp only [β]
        by_cases h2 : 15 / 32 ≤ w.1 2
        · rw [ite_eq_left h2, dite_eq_left h2]
        · rw [ite_eq_right h2, dite_eq_right h2]
          by_cases h3 : -15 / 32 ≤ w.1 2
          · rw [ite_eq_left h3, dite_eq_left h3]
            exact (congrArg H_L (hsc30 _)).symm
          · rw [ite_eq_right h3, dite_eq_right h3, dite_eq_left h4]
      · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h4, dite_eq_right (by linarith), dite_eq_right (by linarith), dite_eq_right h4]
        exact (congrArg (fun v => G.framing (⟨capGVec_a5d (reflectZSphereS2 w), _⟩, v)) hsc20).symm
  · change f3a (1, w) = mirrorFoldStart_a5d G w
    dsimp only [f3a, mirrorFoldStart_a5d]
    by_cases h1 : 17 / 32 ≤ w.1 2
    · rw [dite_eq_left h1, dite_eq_left h1]
    · by_cases h2 : -17 / 32 ≤ w.1 2
      · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_left h2, dite_eq_left h2]
        have hu_eq : max (-1 : ℝ) (min 1 ((32 / 17 : ℝ) * w.1 2)) = (32 / 17 : ℝ) * w.1 2 := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have h1u : 0 ≤ 1 - ((32 / 17 : ℝ) * w.1 2) ^ 2 := by nlinarith
        let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(32 / 17 : ℝ) * w.1 2, -Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2)], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
          rw [Real.sq_sqrt h1u, add_sub_cancel, Real.sqrt_one]⟩
        have hpt_eq : loopPt (1, w.1 2) = boundaryS1ToD2 z1 := Subtype.ext (PiLp.ext fun i => match i with
          | 0 => by simp [loopPt, boundaryS1ToD2, z1, hu_eq]
          | 1 => by
            change (1 - 2 * (1 : ℝ)) * Real.sqrt (1 - max (-1) (min 1 (32 / 17 * w.1 2)) ^ 2) =
              -Real.sqrt (1 - (32 / 17 * w.1 2) ^ 2)
            rw [hu_eq]; ring)
        rw [hpt_eq, hD_loop z1]
        change γ_fun z1 = G.core southPoleS2
        dsimp only [γ_fun]
        by_cases hrt : 0 ≤ z1.1 1
        · rw [ite_eq_left hrt]
          have hsr : Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2) = 0 := by
            have hle : z1.1 1 ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
            have heq : -Real.sqrt (1 - ((32 / 17 : ℝ) * w.1 2) ^ 2) = 0 := le_antisymm hle hrt
            linarith
          have hsq1 : ((32 / 17 : ℝ) * w.1 2) ^ 2 = 1 := by
            have h0 := (Real.sqrt_eq_zero h1u).mp hsr; linarith
          rcases sq_eq_one_iff.mp hsq1 with hp | hn
          · have hw_eq : w.1 2 = 17 / 32 := by linarith
            exact False.elim (h1 (le_of_eq hw_eq.symm))
          · have hw_eq : w.1 2 = -17 / 32 := by linarith
            have harg : (17 / 32 : ℝ) * z1.1 0 = -17 / 32 := by
              change (17 / 32 : ℝ) * ((32 / 17 : ℝ) * w.1 2) = -17 / 32; linarith
            rw [harg, hβ_neg]
        · rw [ite_eq_right hrt]
      · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h2, dite_eq_right h2]

private lemma doubleTubed_stage3b_a5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) :
    ∃ (m₀ : M) (H3b : C(unitInterval × SphereS2, M)),
      (∀ w : SphereS2, H3b (0, w) = mirrorFoldStart_a5d G w) ∧
      (∀ w : SphereS2, H3b (1, w) = m₀) := by
  have ht_c : Continuous (fun p : unitInterval × SphereS2 => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  let liftHem : ClosedD2 → SphereS2 := fun q =>
    ⟨WithLp.toLp 2 ![q.1 0, q.1 1, Real.sqrt (1 - (q.1 0 ^ 2 + q.1 1 ^ 2))], by
      have hq : q.1 0 ^ 2 + q.1 1 ^ 2 ≤ 1 := by
        have h := mem_closedBall_zero_iff.mp q.2
        have h2 : ‖q.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
        simpa [Real.norm_eq_abs, sq_abs] using h2
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (by linarith), add_sub_cancel, Real.sqrt_one]⟩
  have hliftHem_cont : Continuous liftHem := by
    have hq0 : Continuous (fun q : ClosedD2 => q.1 0) :=
      (PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_subtype_val
    have hq1 : Continuous (fun q : ClosedD2 => q.1 1) :=
      (PiLp.continuous_apply 2 _ (1 : Fin 2)).comp continuous_subtype_val
    have hpi : Continuous (fun q : ClosedD2 =>
        ![q.1 0, q.1 1, Real.sqrt (1 - (q.1 0 ^ 2 + q.1 1 ^ 2))]) :=
      continuous_pi fun i => match i with
        | 0 => hq0 | 1 => hq1
        | 2 => Real.continuous_sqrt.comp (continuous_const.sub ((hq0.pow 2).add (hq1.pow 2)))
    exact Continuous.subtype_mk ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi) _
  let gHem : ClosedD2 → M := fun q =>
    if h1 : 17 / 32 ≤ (liftHem q).1 2 then G.core ⟨capGVec_a5d (liftHem q), capGVec_a5d_mem_sphere h1⟩
    else G.core southPoleS2
  have hgHem_cont : Continuous gHem := by
    have hzL : Continuous (fun q : ClosedD2 => (liftHem q).1 2) :=
      (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (continuous_subtype_val.comp hliftHem_cont)
    let A : Set ClosedD2 := {q | 17 / 32 ≤ (liftHem q).1 2}
    let B : Set ClosedD2 := {q | (liftHem q).1 2 ≤ 17 / 32}
    have hA : IsClosed A := isClosed_le continuous_const hzL
    have hB : IsClosed B := isClosed_le hzL continuous_const
    have hcov : A ∪ B = Set.univ := by
      ext q; simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : A.domRestrict gHem = fun q : A =>
          G.core ⟨capGVec_a5d (liftHem q.1), capGVec_a5d_mem_sphere q.2⟩ := by
        funext q; change gHem q.1 = _; dsimp only [gHem]; rw [dite_eq_left (show 17 / 32 ≤ (liftHem q.1).1 2 from q.2)]
      rw [hEq]
      exact G.core.continuous.comp (Continuous.subtype_mk
        (continuousOn_capGVec_a5d.comp_continuous (hliftHem_cont.comp continuous_subtype_val) fun q => q.2) _)
    · refine (continuousOn_const (c := G.core southPoleS2)).congr fun q hq => ?_
      have hq' : (liftHem q).1 2 ≤ 17 / 32 := hq
      dsimp only [gHem]; split_ifs with h1
      · have heq : (liftHem q).1 2 = 17 / 32 := le_antisymm hq' h1
        congr 1; exact Subtype.ext (capGVec_a5d_at_17_32 heq)
      · rfl
  let projXY : unitInterval × SphereS2 → ClosedD2 := fun p =>
    ⟨(1 - p.1.1) • WithLp.toLp 2 ![p.2.1 0, p.2.1 1], by
      have hxy : ‖(WithLp.toLp 2 ![p.2.1 0, p.2.1 1] : Euc 2)‖ ≤ 1 := by
        have hsq : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 ≤ 1 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp p.2.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
          simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; nlinarith [sq_nonneg (p.2.1 2)]
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        exact Real.sqrt_le_one.mpr hsq
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
      nlinarith [p.1.2.1, norm_nonneg (WithLp.toLp 2 ![p.2.1 0, p.2.1 1] : Euc 2)]⟩
  have hprojXY_cont : Continuous projXY := by
    have hw0 : Continuous (fun p : unitInterval × SphereS2 => p.2.1 0) :=
      (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
    have hw1 : Continuous (fun p : unitInterval × SphereS2 => p.2.1 1) :=
      (PiLp.continuous_apply 2 _ (1 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd)
    have hpi : Continuous (fun p : unitInterval × SphereS2 => ![p.2.1 0, p.2.1 1]) :=
      continuous_pi fun i => match i with | 0 => hw0 | 1 => hw1
    exact Continuous.subtype_mk ((continuous_const.sub ht_c).smul
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp hpi)) _
  refine ⟨gHem ⟨0, mem_closedBall_self zero_le_one⟩, ⟨fun p => gHem (projXY p), hgHem_cont.comp hprojXY_cont⟩,
    fun w => ?_, fun w => ?_⟩
  · have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
    have hlift_val : (liftHem (projXY (0, w))).1 = WithLp.toLp 2 ![w.1 0, w.1 1, |w.1 2|] := by
      refine PiLp.ext fun i => ?_
      match i with
      | 0 => change ((1 - (0 : ℝ)) • WithLp.toLp 2 ![w.1 0, w.1 1]) 0 = w.1 0; simp
      | 1 => change ((1 - (0 : ℝ)) • WithLp.toLp 2 ![w.1 0, w.1 1]) 1 = w.1 1; simp
      | 2 =>
        change Real.sqrt (1 - (((1 - (0 : ℝ)) • WithLp.toLp 2 ![w.1 0, w.1 1]) 0 ^ 2 +
          ((1 - (0 : ℝ)) • WithLp.toLp 2 ![w.1 0, w.1 1]) 1 ^ 2)) = |w.1 2|
        simp only [sub_zero, one_smul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hsq, sub_sub_cancel, Real.sqrt_sq_eq_abs]
    change gHem (projXY (0, w)) = mirrorFoldStart_a5d G w
    dsimp only [gHem, mirrorFoldStart_a5d]
    by_cases h1 : 17 / 32 ≤ w.1 2
    · have hlw : liftHem (projXY (0, w)) = w := Subtype.ext (by
        rw [hlift_val, abs_of_nonneg (by linarith)]
        exact PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl)
      rw [hlw, dite_eq_left h1, dite_eq_left h1]
    · by_cases h2 : -17 / 32 ≤ w.1 2
      · rw [dite_eq_right h1, dite_eq_left h2]
        by_cases heq : w.1 2 = -17 / 32
        · have hz_eq : (liftHem (projXY (0, w))).1 2 = 17 / 32 := by
            rw [hlift_val]; change |w.1 2| = 17 / 32; rw [heq]; norm_num
          rw [dite_eq_left (le_of_eq hz_eq.symm)]
          congr 1; exact Subtype.ext (capGVec_a5d_at_17_32 hz_eq)
        · have hnot : ¬ (17 / 32 ≤ (liftHem (projXY (0, w))).1 2) := by
            rw [hlift_val]; change ¬ (17 / 32 ≤ |w.1 2|)
            push Not; exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne h2 (Ne.symm heq)], not_le.mp h1⟩
          rw [dite_eq_right hnot]
      · push Not at h1 h2
        have hlw : liftHem (projXY (0, w)) = reflectZSphereS2 w := Subtype.ext (by
          rw [hlift_val, abs_of_neg (by linarith)]
          exact PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl)
        rw [hlw, dite_eq_left (by change 17 / 32 ≤ -w.1 2; linarith),
          dite_eq_right (not_le.mpr h1), dite_eq_right (not_le.mpr h2)]
  · change gHem (projXY (1, w)) = gHem ⟨0, mem_closedBall_self zero_le_one⟩
    congr 1; exact Subtype.ext (by change (1 - (1 : ℝ)) • _ = 0; rw [sub_self, zero_smul])

/-- **Explicit 3-Stage Nullhomotopy Contraction of a Double-Tubed Annular Clifford Dual
(`doubleTubed_nullhomotopic_4d`)**:
Even when the partner sphere `G : AnnularCInfFramedSphere M K` is **NON-nullhomotopic** (`[G] ≠ 0 ∈ π₂(M)`!),
contracts `(N.toAnnularCInfFramedSphere).core : SphereS2 → M` to a point in 3 explicit stages:
- Stage 1: linearly pinch both necks inside `N.ψ₁(Euc4), N.ψ₂(Euc4)` to solid caps + 1D arcs.
- Stage 2: contract `L.core` via `H_L` AND linearly slide `(1 - t) • v₁`, `(1 - t) • v₂` to `0` inside `G.framing`.
- Stage 3a: fill the resulting 1D closed loop `β` via `hfill_M`.
- Stage 3b: contract the remaining `z ↦ -z` mirror-symmetric map factoring through `ClosedD2` linearly to a point! -/
theorem doubleTubed_nullhomotopic_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ D_loop : C(ClosedD2, M), ∀ z : BoundaryS1, D_loop (boundaryS1ToD2 z) = γ z) :
    ∃ H : C(Metric.closedBall (0 : Euc 3) 1, M),
      ∀ w : SphereS2, H ⟨w.1, mem_closedBall_zero_iff.mpr
        (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = N.toAnnularCInfFramedSphere.core w := by
  let H1 : C(unitInterval × SphereS2, M) := ⟨stage1Fun_a5d N, continuous_stage1Fun_a5d N⟩
  let H2 : C(unitInterval × SphereS2, M) := ⟨stage2Fun_a5d N H_L, continuous_stage2Fun_a5d N H_L hHL_bdy⟩
  obtain ⟨H3a, hH3a_0, hH3a_1⟩ := doubleTubed_stage3a_a5d N H_L hHL_bdy hfill_M
  obtain ⟨m₀, H3b, hH3b_0, hH3b_1⟩ := doubleTubed_stage3b_a5d G
  obtain ⟨H12, hH12_0, hH12_1⟩ := homotopy_trans_a5d H1 H2 (stage1_stage2_match_a5d N H_L hHL_bdy)
  obtain ⟨H123a, hH123a_0, hH123a_1⟩ := homotopy_trans_a5d H12 H3a (fun w => (hH12_1 w).trans (hH3a_0 w).symm)
  obtain ⟨H_all, hHall_0, hHall_1⟩ := homotopy_trans_a5d H123a H3b (fun w => (hH123a_1 w).trans ((hH3a_1 w).trans (hH3b_0 w).symm))
  exact nullhomotopy_ball_of_homotopy_const_a5d H_all
    (fun w => (hHall_0 w).trans ((hH123a_0 w).trans ((hH12_0 w).trans (stage1Fun_a5d_zero N w))))
    (fun w => (hHall_1 w).trans (hH3b_1 w))

/-- **Unconditional Upgrade of a Double-Tubed Annular Clifford Dual to a Genuine `CInfFramedSphere M K`
(`doubleTubed_to_cinfFramedSphere_4d`)**:
Combines `doubleTubed_nullhomotopic_4d` with `AnnularCInfFramedSphere.toCInfFramedSphere_of_nullhomotopic`
to upgrade `D := N.toAnnularCInfFramedSphere` (even when `G` is **NON-nullhomotopic**!) into a genuine
`g : CInfFramedSphere M K` with IDENTICAL `framing`, `core`, `sphereLocalCoreMap4D`,
`sphereLocalFramedMap4D`, and full 4D `bijective_fderiv`! -/
theorem doubleTubed_to_cinfFramedSphere_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hL_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (L.framing (x, v)) ∘ annularSphereLocalFramedMap4D L x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ D_loop : C(ClosedD2, M), ∀ z : BoundaryS1, D_loop (boundaryS1ToD2 z) = γ z) :
    let D := N.toAnnularCInfFramedSphere
    ∃ g : CInfFramedSphere M K,
      g.framing = D.framing ∧
      (∀ w : SphereS2, sphereLocalCoreMap4D g w = annularSphereLocalCoreMap4D D w) ∧
      (∀ w : SphereS2, sphereLocalFramedMap4D g w = annularSphereLocalFramedMap4D D w) ∧
      (∀ (x : SphereS2) (v : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ sphereLocalFramedMap4D g x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) := by
  intro D
  obtain ⟨H_ball, hH_bdy⟩ := doubleTubed_nullhomotopic_4d N H_L hHL_bdy hfill_M
  obtain ⟨g, hfr, hExt⟩ := D.toCInfFramedSphere_of_nullhomotopic H_ball hH_bdy
  have hcore_eq : ∀ w : SphereS2, sphereLocalCoreMap4D g w = annularSphereLocalCoreMap4D D w := fun w => by
    funext u; exact hExt w u 0
  have hframed_eq : ∀ w : SphereS2, sphereLocalFramedMap4D g w = annularSphereLocalFramedMap4D D w := fun w => by
    funext z; exact hExt w (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2
  refine ⟨g, hfr, hcore_eq, hframed_eq, fun x v => ?_⟩
  rw [hfr, hframed_eq x]
  exact N.bijective_fderiv hL_bij hG_bij x v

end Part3CNullhomotopyUpgrade

end Poincare4DModern.Outer

