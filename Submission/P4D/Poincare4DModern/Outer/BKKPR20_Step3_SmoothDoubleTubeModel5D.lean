import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalStep3Bridge5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Smooth-Across-Boundary Double-Tubed Annular Sphere Model & `S²` Reparametrizations

This module resolves the two subtle model-level compatibility requirements needed to construct
genuinely smooth (`C^∞`) ambient double-tubed Clifford duals `ψ₁, ψ₂ : Euc4 → M` unconditionally:

1. **Part 1 — Exact `S²` Diffeomorphisms & 4D-Orientation-Preserving Reversal**:
   - `AnnularCInfFramedSphere.flipNormalV1`: flips `(v₀, v₁) ↦ (v₀, -v₁)`, preserving `.core`
     identically while toggling ambient 4D framing orientation (`ori(G) = ori(L)`).
   - `AnnularCInfFramedSphere.reverseOrientZ4D`: applies `z ↦ -z` on `S²` AND `(v₀, v₁) ↦ (-v₀, v₁)`
     on the normal fiber, reversing core orientation (flipping all algebraic intersection signs!)
     while **preserving** ambient 4D framing orientation so BOTH necks `ψ₁, ψ₂` stay orientation-preserving!
   - Explicit rational `S²` diffeomorphisms `mobiusBoostY`, `mobiusBoostZ`, `sphereLatStretch`,
     and `AnnularCInfFramedSphere.reparamS2` preserving `bijective_fderiv` and transverse signs.

2. **Part 2 — Smooth-Across-`r = 1` Caps (`smoothSouthCapDisk`, `smoothNorthCapDiskL`, `smoothSouthCapDiskL`)**:
   - Replaces the kinked `r = 1` spherical caps (`3/2 ≠ 1/2` derivative jump) with globally `C^∞`
     maps on `{w : Euc 2 | ‖w‖ < 3}` landing in `SphereS2`, polynomial-in-`r²` near `w = 0`,
     matching `doubleCapNorth` / `doubleBeltMid` / `doubleCapSouth` **identically** on `1 ≤ ‖w‖ < 3`!

3. **Part 3 — `SmoothDoubleTubeNeckData` & Framing Bijectivity**:
   - Defines `SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂` using `gNeg := (G.shiftFrame v₂ ...).reverseOrientZ4D`
     and the smooth-across-`r = 1` cap identities, proving `toAnnularCInfFramedSphere`, `range_core_subset`,
     and `bijective_fderiv`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Part 1 — Exact `S²` Reparametrizations & 4D-Orientation-Preserving Reversal -/

section Part1SphereReparams

/-- Normal-fiber reflection `(v₀, v₁) ↦ (-v₀, v₁)` on `Euc 2`. -/
def reflectV0Euc2CLE : Euc 2 ≃L[ℝ] Euc 2 :=
  ({ toFun := fun v => WithLp.toLp 2 ![-v 0, v 1]
     invFun := fun v => WithLp.toLp 2 ![-v 0, v 1]
     left_inv := fun v => PiLp.ext fun i => match i with | 0 => by simp | 1 => rfl
     right_inv := fun v => PiLp.ext fun i => match i with | 0 => by simp | 1 => rfl
     map_add' := fun a b => PiLp.ext fun i => match i with | 0 => by simp; ring | 1 => rfl
     map_smul' := fun c a => PiLp.ext fun i => match i with | 0 => by simp | 1 => rfl } :
    Euc 2 ≃ₗ[ℝ] Euc 2).toContinuousLinearEquiv

lemma reflectV0Euc2CLE_norm (v : Euc 2) : ‖reflectV0Euc2CLE v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  congr 1; simp [reflectV0Euc2CLE, Real.norm_eq_abs, sq_abs]

lemma reflectV0Euc2CLE_zero : reflectV0Euc2CLE 0 = 0 := map_zero _

/-- Normal-fiber reflection `(v₀, v₁) ↦ (-v₀, v₁)` on `ClosedD2`. -/
def reflectV0ClosedD2 : ClosedD2 ≃ₜ ClosedD2 where
  toFun := fun v => ⟨reflectV0Euc2CLE v.1, by
    rw [mem_closedBall_zero_iff, reflectV0Euc2CLE_norm]; exact mem_closedBall_zero_iff.mp v.2⟩
  invFun := fun v => ⟨reflectV0Euc2CLE v.1, by
    rw [mem_closedBall_zero_iff, reflectV0Euc2CLE_norm]; exact mem_closedBall_zero_iff.mp v.2⟩
  left_inv := fun v => Subtype.ext (reflectV0Euc2CLE.left_inv v.1)
  right_inv := fun v => Subtype.ext (reflectV0Euc2CLE.right_inv v.1)
  continuous_toFun := continuous_induced_rng.mpr (reflectV0Euc2CLE.continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (reflectV0Euc2CLE.continuous.comp continuous_subtype_val)

/-- Normal-fiber reflection `(v₀, v₁) ↦ (v₀, -v₁)` on `Euc 2`. -/
def reflectV1Euc2CLE : Euc 2 ≃L[ℝ] Euc 2 :=
  ({ toFun := fun v => WithLp.toLp 2 ![v 0, -v 1]
     invFun := fun v => WithLp.toLp 2 ![v 0, -v 1]
     left_inv := fun v => PiLp.ext fun i => match i with | 0 => rfl | 1 => by simp
     right_inv := fun v => PiLp.ext fun i => match i with | 0 => rfl | 1 => by simp
     map_add' := fun a b => PiLp.ext fun i => match i with | 0 => rfl | 1 => by simp; ring
     map_smul' := fun c a => PiLp.ext fun i => match i with | 0 => rfl | 1 => by simp } :
    Euc 2 ≃ₗ[ℝ] Euc 2).toContinuousLinearEquiv

lemma reflectV1Euc2CLE_norm (v : Euc 2) : ‖reflectV1Euc2CLE v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  congr 1; simp [reflectV1Euc2CLE, Real.norm_eq_abs, sq_abs]

/-- Normal-fiber reflection `(v₀, v₁) ↦ (v₀, -v₁)` on `ClosedD2`. -/
def reflectV1ClosedD2 : ClosedD2 ≃ₜ ClosedD2 where
  toFun := fun v => ⟨reflectV1Euc2CLE v.1, by
    rw [mem_closedBall_zero_iff, reflectV1Euc2CLE_norm]; exact mem_closedBall_zero_iff.mp v.2⟩
  invFun := fun v => ⟨reflectV1Euc2CLE v.1, by
    rw [mem_closedBall_zero_iff, reflectV1Euc2CLE_norm]; exact mem_closedBall_zero_iff.mp v.2⟩
  left_inv := fun v => Subtype.ext (reflectV1Euc2CLE.left_inv v.1)
  right_inv := fun v => Subtype.ext (reflectV1Euc2CLE.right_inv v.1)
  continuous_toFun := continuous_induced_rng.mpr (reflectV1Euc2CLE.continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (reflectV1Euc2CLE.continuous.comp continuous_subtype_val)

/-- Flip normal coordinate `v₁ ↦ -v₁` on an `AnnularCInfFramedSphere`: keeps `.core` and
`Set.range .framing` identical while reversing ambient 4D framing orientation. -/
def AnnularCInfFramedSphere.flipNormalV1
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) : AnnularCInfFramedSphere M K where
  framing :=
    { toFun := fun p => g.framing (p.1, reflectV1ClosedD2 p.2)
      continuous_toFun := g.framing.continuous.comp
        (continuous_fst.prodMk (reflectV1ClosedD2.continuous.comp continuous_snd)) }
  disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨⟨w, v⟩, rfl⟩; exact ⟨(w, reflectV1ClosedD2 v), rfl⟩)
  locally_injective := fun p => by
    obtain ⟨U, hU, hU_inj⟩ := g.locally_injective (p.1, reflectV1ClosedD2 p.2)
    let φ : SphereS2 × ClosedD2 ≃ₜ SphereS2 × ClosedD2 :=
      (Homeomorph.refl SphereS2).prodCongr reflectV1ClosedD2
    exact ⟨φ ⁻¹' U, φ.continuous.continuousAt.preimage_mem_nhds hU,
      fun a ha b hb hEq => φ.injective (hU_inj ha hb hEq)⟩
  extMap := fun p => g.extMap (p.1, reflectV1Euc2CLE p.2)
  contMDiffOn_extMap := g.contMDiffOn_extMap.comp
    (contDiff_fst.prodMk (reflectV1Euc2CLE.contDiff.comp contDiff_snd)).contMDiff.contMDiffOn
    (fun _ hp => ⟨hp.1, trivial⟩)
  extMap_eq := fun x v => g.extMap_eq x (reflectV1ClosedD2 v)

lemma AnnularCInfFramedSphere.flipNormalV1_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (w : SphereS2) :
    g.flipNormalV1.core w = g.core w := by
  change g.framing (w, reflectV1ClosedD2 ⟨0, _⟩) = g.framing (w, ⟨0, _⟩)
  congr 1; exact Prod.ext rfl (Subtype.ext (map_zero reflectV1Euc2CLE))

lemma AnnularCInfFramedSphere.flipNormalV1_range_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) :
    Set.range g.flipNormalV1.framing = Set.range g.framing := by
  ext m; constructor
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨(w, reflectV1ClosedD2 v), rfl⟩
  · rintro ⟨⟨w, v⟩, rfl⟩
    exact ⟨(w, reflectV1ClosedD2.symm v), by
      change g.framing (w, reflectV1ClosedD2 (reflectV1ClosedD2.symm v)) = _
      rw [reflectV1ClosedD2.apply_symm_apply]⟩

lemma AnnularCInfFramedSphere.flipNormalV1_bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    (hbij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ annularSphereLocalFramedMap4D g x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.flipNormalV1.framing (x, v)) ∘ annularSphereLocalFramedMap4D g.flipNormalV1 x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let L : Euc4 ≃L[ℝ] Euc4 :=
    ({ toFun := fun z => WithLp.toLp 2 ![z 0, z 1, z 2, -z 3]
       invFun := fun z => WithLp.toLp 2 ![z 0, z 1, z 2, -z 3]
       left_inv := fun z => PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => by simp
       right_inv := fun z => PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => by simp
       map_add' := fun a b => PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => by simp; ring
       map_smul' := fun c a => PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => by simp } :
      Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  let v' := reflectV1ClosedD2 v
  have hLz : L z₀ = euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1) := by
    refine PiLp.ext fun i => match i with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have hcomp : chartAt Euc4 (g.flipNormalV1.framing (x, v)) ∘ annularSphereLocalFramedMap4D g.flipNormalV1 x =
      (chartAt Euc4 (g.framing (x, v')) ∘ annularSphereLocalFramedMap4D g x) ∘ L := by
    funext z
    change chartAt Euc4 (g.framing (x, v'))
        (g.extMap (sphereLocalParam4D x (euc4ToEuc2Prod z).1, reflectV1Euc2CLE (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.framing (x, v'))
        (g.extMap (sphereLocalParam4D x (euc4ToEuc2Prod (L z)).1, (euc4ToEuc2Prod (L z)).2))
    apply congrArg (chartAt Euc4 (g.framing (x, v')))
    apply congrArg g.extMap
    exact Prod.ext (congrArg (sphereLocalParam4D x) (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl))
      (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
  have hdiff : DifferentiableAt ℝ (chartAt Euc4 (g.framing (x, v')) ∘ annularSphereLocalFramedMap4D g x) (L z₀) := by
    rw [hLz]
    have hmd := (contMDiff_annularSphereLocalFramedMap4D g x).contMDiffAt (x := euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1))
    have hpt : annularSphereLocalFramedMap4D g x (euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1)) = g.framing (x, v') := by
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact g.extMap_eq x v'
    have hsrc : annularSphereLocalFramedMap4D g x (euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1)) ∈
        (chartAt Euc4 (g.framing (x, v'))).source := by
      rw [hpt]; exact mem_chart_source Euc4 _
    have hc := (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g.framing (x, v')))).contMDiffAt
      ((chartAt Euc4 (g.framing (x, v'))).open_source.mem_nhds hsrc)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hmd)).differentiableAt (by simp)
  rw [hcomp, fderiv_comp z₀ hdiff L.differentiableAt, hLz]
  have hLfd : fderiv ℝ (L : Euc4 → Euc4) z₀ = (L : Euc4 →L[ℝ] Euc4) := L.toContinuousLinearMap.fderiv
  rw [hLfd]
  exact (hbij x v').comp L.bijective

/-- **4D-Orientation-Preserving Sphere Reversal (`AnnularCInfFramedSphere.reverseOrientZ4D`)**:
Applies `z ↦ -z` on `S²` AND `(v₀, v₁) ↦ (-v₀, v₁)` on `ClosedD2`, reversing the `S²` core orientation
(flipping every algebraic intersection sign!) while **preserving** the ambient 4D framing orientation
so BOTH double-tubing necks `ψ₁` and `ψ₂` remain orientation-preserving! -/
def AnnularCInfFramedSphere.reverseOrientZ4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) : AnnularCInfFramedSphere M K where
  framing :=
    { toFun := fun p => g.framing (reflectZSphereS2 p.1, reflectV0ClosedD2 p.2)
      continuous_toFun := g.framing.continuous.comp
        ((reflectZSphereS2.continuous.comp continuous_fst).prodMk
          (reflectV0ClosedD2.continuous.comp continuous_snd)) }
  disjoint_K := g.disjoint_K.mono_left
    (by rintro _ ⟨⟨w, v⟩, rfl⟩; exact ⟨(reflectZSphereS2 w, reflectV0ClosedD2 v), rfl⟩)
  locally_injective := fun p => by
    obtain ⟨U, hU, hU_inj⟩ := g.locally_injective (reflectZSphereS2 p.1, reflectV0ClosedD2 p.2)
    let φ : SphereS2 × ClosedD2 ≃ₜ SphereS2 × ClosedD2 :=
      reflectZSphereS2.prodCongr reflectV0ClosedD2
    exact ⟨φ ⁻¹' U, φ.continuous.continuousAt.preimage_mem_nhds hU,
      fun a ha b hb hEq => φ.injective (hU_inj ha hb hEq)⟩
  extMap := fun p => g.extMap (reflectZEuc3CLE p.1, reflectV0Euc2CLE p.2)
  contMDiffOn_extMap := g.contMDiffOn_extMap.comp
    ((reflectZEuc3CLE.contDiff.comp contDiff_fst).prodMk
      (reflectV0Euc2CLE.contDiff.comp contDiff_snd)).contMDiff.contMDiffOn
    (fun p hp => ⟨reflectZEuc3CLE_ne_zero hp.1, trivial⟩)
  extMap_eq := fun x v => g.extMap_eq (reflectZSphereS2 x) (reflectV0ClosedD2 v)

lemma AnnularCInfFramedSphere.reverseOrientZ4D_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (w : SphereS2) :
    g.reverseOrientZ4D.core w = g.core (reflectZSphereS2 w) := by
  change g.framing (reflectZSphereS2 w, reflectV0ClosedD2 ⟨0, _⟩) = g.framing (reflectZSphereS2 w, ⟨0, _⟩)
  congr 1; exact Prod.ext rfl (Subtype.ext reflectV0Euc2CLE_zero)

lemma AnnularCInfFramedSphere.reverseOrientZ4D_core_eq_reverseOrientZ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) :
    g.reverseOrientZ4D.core = g.reverseOrientZ.core :=
  DFunLike.ext _ _ fun w => (g.reverseOrientZ4D_core w).trans (g.reverseOrientZ_core w).symm

lemma AnnularCInfFramedSphere.reverseOrientZ4D_localCoreMap_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (w : SphereS2) :
    annularSphereLocalCoreMap4D g.reverseOrientZ4D w = annularSphereLocalCoreMap4D g.reverseOrientZ w := by
  funext u
  change g.extMap (reflectZEuc3CLE (sphereLocalParam4D w u), reflectV0Euc2CLE 0) =
    g.extMap (reflectZEuc3CLE (sphereLocalParam4D w u), 0)
  rw [reflectV0Euc2CLE_zero]

lemma AnnularCInfFramedSphere.reverseOrientZ4D_range_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) :
    Set.range g.reverseOrientZ4D.framing = Set.range g.framing := by
  ext m; constructor
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨(reflectZSphereS2 w, reflectV0ClosedD2 v), rfl⟩
  · rintro ⟨⟨w, v⟩, rfl⟩
    exact ⟨(reflectZSphereS2.symm w, reflectV0ClosedD2.symm v), by
      change g.framing (reflectZSphereS2 (reflectZSphereS2.symm w), reflectV0ClosedD2 (reflectV0ClosedD2.symm v)) = _
      rw [reflectZSphereS2.apply_symm_apply, reflectV0ClosedD2.apply_symm_apply]⟩

lemma AnnularCInfFramedSphere.reverseOrientZ4D_bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    (hbij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ annularSphereLocalFramedMap4D g x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.reverseOrientZ4D.framing (x, v)) ∘ annularSphereLocalFramedMap4D g.reverseOrientZ4D x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let L : Euc4 ≃L[ℝ] Euc4 :=
    ({ toFun := fun z => WithLp.toLp 2 ![z 0, z 1, -z 2, z 3]
       invFun := fun z => WithLp.toLp 2 ![z 0, z 1, -z 2, z 3]
       left_inv := fun z => PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => by simp | 3 => rfl
       right_inv := fun z => PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => by simp | 3 => rfl
       map_add' := fun a b => PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => by simp; ring | 3 => rfl
       map_smul' := fun c a => PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => by simp | 3 => rfl } :
      Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  let v' := reflectV0ClosedD2 v
  have hLz : L z₀ = euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1) :=
    PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
  have hcomp : chartAt Euc4 (g.reverseOrientZ4D.framing (x, v)) ∘ annularSphereLocalFramedMap4D g.reverseOrientZ4D x =
      (chartAt Euc4 (g.reverseOrientZ.framing (x, v')) ∘ annularSphereLocalFramedMap4D g.reverseOrientZ x) ∘ L := by
    funext z
    change chartAt Euc4 (g.reverseOrientZ.framing (x, v'))
        (g.extMap (reflectZEuc3CLE (sphereLocalParam4D x (euc4ToEuc2Prod z).1), reflectV0Euc2CLE (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.reverseOrientZ.framing (x, v'))
        (g.extMap (reflectZEuc3CLE (sphereLocalParam4D x (euc4ToEuc2Prod (L z)).1), (euc4ToEuc2Prod (L z)).2))
    apply congrArg (chartAt Euc4 (g.reverseOrientZ.framing (x, v')))
    apply congrArg g.extMap
    exact Prod.ext
      (congrArg reflectZEuc3CLE (congrArg (sphereLocalParam4D x) (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)))
      (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
  have hdiff : DifferentiableAt ℝ
      (chartAt Euc4 (g.reverseOrientZ.framing (x, v')) ∘ annularSphereLocalFramedMap4D g.reverseOrientZ x) (L z₀) := by
    rw [hLz]
    have hmd := (contMDiff_annularSphereLocalFramedMap4D g.reverseOrientZ x).contMDiffAt
      (x := euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1))
    have hpt : annularSphereLocalFramedMap4D g.reverseOrientZ x (euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1)) =
        g.reverseOrientZ.framing (x, v') := by
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact g.reverseOrientZ.extMap_eq x v'
    have hsrc : annularSphereLocalFramedMap4D g.reverseOrientZ x (euc2ProdToEuc4 (sphereLocalCoord4D x, v'.1)) ∈
        (chartAt Euc4 (g.reverseOrientZ.framing (x, v'))).source := by
      rw [hpt]; exact mem_chart_source Euc4 _
    have hc := (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g.reverseOrientZ.framing (x, v')))).contMDiffAt
      ((chartAt Euc4 (g.reverseOrientZ.framing (x, v'))).open_source.mem_nhds hsrc)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hmd)).differentiableAt (by simp)
  rw [hcomp, fderiv_comp z₀ hdiff L.differentiableAt, hLz]
  have hLfd : fderiv ℝ (L : Euc4 → Euc4) z₀ = (L : Euc4 →L[ℝ] Euc4) := L.toContinuousLinearMap.fderiv
  rw [hLfd]
  exact (g.reverseOrientZ_bijective_fderiv hbij x v').comp L.bijective

theorem manifoldTransverseSign4D_annular_reverseOrientZ4D_right
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    (f : Euc 2 → M) (g : AnnularCInfFramedSphere M K) (x₀ : Euc 2) (y : SphereS2)
    (hhit : f x₀ = g.core (reflectZSphereS2 y)) :
    manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D g.reverseOrientZ4D y) x₀ (sphereLocalCoord4D y) =
      -manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D g (reflectZSphereS2 y)) x₀
        (sphereLocalCoord4D (reflectZSphereS2 y)) := by
  rw [g.reverseOrientZ4D_localCoreMap_eq y]
  exact manifoldTransverseSign4D_annular_reverseOrientZ_right orient g y (hhit.trans (g.reverseOrientZ_core y).symm)

/-- Möbius boost along the `y`-axis (`|μ| < 1`): global `C^∞` orientation-preserving diffeomorphism
of `S²`, inverse `mobiusBoostY (-μ)`, fixing `(0, ±1, 0)` pointwise and sending
`northPoleS2 ↦ (0, μ, √(1 - μ²))`, `southPoleS2 ↦ (0, μ, -√(1 - μ²))`! -/
def mobiusBoostY (μ : ℝ) (w : Euc 3) : Euc 3 :=
  let s := Real.sqrt (1 - μ ^ 2)
  let d := 1 + μ * w 1
  WithLp.toLp 2 ![s * w 0 / d, (w 1 + μ) / d, s * w 2 / d]

lemma mobiusBoostY_denom_pos {μ : ℝ} (hμ : |μ| < 1) {w : SphereS2} : 0 < 1 + μ * w.1 1 := by
  have hw1 : |w.1 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 (1 : Fin 3)).trans
      (mem_sphere_zero_iff_norm.mp w.2).le
  have habs : |μ * w.1 1| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hw1 (abs_nonneg μ)).trans_lt (by simpa using hμ)
  linarith [(abs_lt.mp habs).1]

lemma mobiusBoostY_mem_sphere {μ : ℝ} (hμ : |μ| < 1) (w : SphereS2) :
    mobiusBoostY μ w.1 ∈ SphereS2 := by
  have hd : 0 < 1 + μ * w.1 1 := mobiusBoostY_denom_pos hμ
  have hμ2 : 0 ≤ 1 - μ ^ 2 := by have := abs_lt.mp hμ; nlinarith
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [mobiusBoostY, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsum : (Real.sqrt (1 - μ ^ 2) * w.1 0 / (1 + μ * w.1 1)) ^ 2 +
      ((w.1 1 + μ) / (1 + μ * w.1 1)) ^ 2 +
      (Real.sqrt (1 - μ ^ 2) * w.1 2 / (1 + μ * w.1 1)) ^ 2 = 1 := by
    have hsq : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hμ2
    field_simp [hd.ne']
    rw [hsq]; nlinarith
  rw [hsum, Real.sqrt_one]

lemma mobiusBoostY_comp_neg {μ : ℝ} (hμ : |μ| < 1) (w : SphereS2) :
    mobiusBoostY (-μ) (mobiusBoostY μ w.1) = w.1 := by
  have hd : 0 < 1 + μ * w.1 1 := mobiusBoostY_denom_pos hμ
  have hμ2 : 0 < 1 - μ ^ 2 := by have := abs_lt.mp hμ; nlinarith
  have hsq : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hμ2.le
  have hden2 : 1 + -μ * ((w.1 1 + μ) / (1 + μ * w.1 1)) = (1 - μ ^ 2) / (1 + μ * w.1 1) := by
    field_simp [hd.ne']; ring
  refine PiLp.ext fun i => ?_
  match i with
  | 0 =>
    simp only [mobiusBoostY, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_sq]
    rw [hden2]; field_simp [hd.ne', hμ2.ne']; rw [hsq]
  | 1 =>
    simp only [mobiusBoostY, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_sq]
    rw [hden2, div_div_eq_mul_div, add_mul, div_mul_cancel₀ _ hd.ne', div_eq_iff hμ2.ne']; ring
  | 2 =>
    simp only [mobiusBoostY, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_sq]
    rw [hden2]; field_simp [hd.ne', hμ2.ne']; rw [hsq]

lemma contDiffAt_mobiusBoostY {μ : ℝ} (hμ : |μ| < 1) (w : SphereS2) :
    ContDiffAt ℝ ∞ (mobiusBoostY μ) w.1 := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w.1 := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun x : Euc 3 => 1 + μ * x 1) w.1 :=
    contDiffAt_const.add (contDiffAt_const.mul (hc 1))
  have hd_ne : 1 + μ * w.1 1 ≠ 0 := (mobiusBoostY_denom_pos hμ).ne'
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 =>
      ![Real.sqrt (1 - μ ^ 2) * x 0 / (1 + μ * x 1), (x 1 + μ) / (1 + μ * x 1),
        Real.sqrt (1 - μ ^ 2) * x 2 / (1 + μ * x 1)]) w.1 :=
    contDiffAt_pi.mpr fun i => match i with
      | 0 => (contDiffAt_const.mul (hc 0)).div hd hd_ne
      | 1 => ((hc 1).add contDiffAt_const).div hd hd_ne
      | 2 => (contDiffAt_const.mul (hc 2)).div hd hd_ne
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w.1 hpi

/-- Möbius boost along the `z`-axis (`|μ| < 1`): global `C^∞` orientation-preserving diffeomorphism
of `S²`, inverse `mobiusBoostZ (-μ)`, fixing `northPoleS2` and `southPoleS2` pointwise! -/
def mobiusBoostZ (μ : ℝ) (w : Euc 3) : Euc 3 :=
  let s := Real.sqrt (1 - μ ^ 2)
  let d := 1 + μ * w 2
  WithLp.toLp 2 ![s * w 0 / d, s * w 1 / d, (w 2 + μ) / d]

lemma mobiusBoostZ_denom_pos {μ : ℝ} (hμ : |μ| < 1) {w : SphereS2} : 0 < 1 + μ * w.1 2 := by
  have hw2 : |w.1 2| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 (2 : Fin 3)).trans
      (mem_sphere_zero_iff_norm.mp w.2).le
  have habs : |μ * w.1 2| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hw2 (abs_nonneg μ)).trans_lt (by simpa using hμ)
  linarith [(abs_lt.mp habs).1]

lemma mobiusBoostZ_mem_sphere {μ : ℝ} (hμ : |μ| < 1) (w : SphereS2) :
    mobiusBoostZ μ w.1 ∈ SphereS2 := by
  have hd : 0 < 1 + μ * w.1 2 := mobiusBoostZ_denom_pos hμ
  have hμ2 : 0 ≤ 1 - μ ^ 2 := by have := abs_lt.mp hμ; nlinarith
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [mobiusBoostZ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsum : (Real.sqrt (1 - μ ^ 2) * w.1 0 / (1 + μ * w.1 2)) ^ 2 +
      (Real.sqrt (1 - μ ^ 2) * w.1 1 / (1 + μ * w.1 2)) ^ 2 +
      ((w.1 2 + μ) / (1 + μ * w.1 2)) ^ 2 = 1 := by
    have hsq : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hμ2
    field_simp [hd.ne']
    rw [hsq]; nlinarith
  rw [hsum, Real.sqrt_one]

lemma mobiusBoostZ_comp_neg {μ : ℝ} (hμ : |μ| < 1) (w : SphereS2) :
    mobiusBoostZ (-μ) (mobiusBoostZ μ w.1) = w.1 := by
  have hd : 0 < 1 + μ * w.1 2 := mobiusBoostZ_denom_pos hμ
  have hμ2 : 0 < 1 - μ ^ 2 := by have := abs_lt.mp hμ; nlinarith
  have hsq : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hμ2.le
  have hden2 : 1 + -μ * ((w.1 2 + μ) / (1 + μ * w.1 2)) = (1 - μ ^ 2) / (1 + μ * w.1 2) := by
    field_simp [hd.ne']; ring
  refine PiLp.ext fun i => ?_
  match i with
  | 0 =>
    simp only [mobiusBoostZ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_sq]
    rw [hden2]; field_simp [hd.ne', hμ2.ne']; rw [hsq]
  | 1 =>
    simp only [mobiusBoostZ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_sq]
    rw [hden2]; field_simp [hd.ne', hμ2.ne']; rw [hsq]
  | 2 =>
    simp only [mobiusBoostZ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_sq]
    rw [hden2, div_div_eq_mul_div, add_mul, div_mul_cancel₀ _ hd.ne', div_eq_iff hμ2.ne']; ring

lemma contDiffAt_mobiusBoostZ {μ : ℝ} (hμ : |μ| < 1) (w : SphereS2) :
    ContDiffAt ℝ ∞ (mobiusBoostZ μ) w.1 := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w.1 := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun x : Euc 3 => 1 + μ * x 2) w.1 :=
    contDiffAt_const.add (contDiffAt_const.mul (hc 2))
  have hd_ne : 1 + μ * w.1 2 ≠ 0 := (mobiusBoostZ_denom_pos hμ).ne'
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 =>
      ![Real.sqrt (1 - μ ^ 2) * x 0 / (1 + μ * x 2),
        Real.sqrt (1 - μ ^ 2) * x 1 / (1 + μ * x 2), (x 2 + μ) / (1 + μ * x 2)]) w.1 :=
    contDiffAt_pi.mpr fun i => match i with
      | 0 => (contDiffAt_const.mul (hc 0)).div hd hd_ne
      | 1 => (contDiffAt_const.mul (hc 1)).div hd hd_ne
      | 2 => ((hc 2).add contDiffAt_const).div hd hd_ne
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w.1 hpi

/-- Polar latitude stretch `sphereLatStretch c` (`c > 0`): global `C^∞` orientation-preserving
diffeomorphism of `S²`, inverse `sphereLatStretch c⁻¹`, fixing `northPoleS2`, `southPoleS2`,
and the ENTIRE equator `{z = 0}` pointwise, while shrinking BOTH polar caps `{|z| ≥ 7/8}` into
`O(1/c)` neighborhoods of `±e₃`! -/
def sphereLatStretch (c : ℝ) (w : Euc 3) : Euc 3 :=
  let d := Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + (c * w 2) ^ 2)
  WithLp.toLp 2 ![w 0 / d, w 1 / d, c * w 2 / d]

lemma sphereLatStretch_rad_pos {c : ℝ} (hc : 0 < c) {w : SphereS2} :
    0 < w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2 := by
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  by_cases h2 : w.1 2 = 0
  · rw [h2] at hw_sq ⊢; simp only [mul_zero, zero_pow two_ne_zero, add_zero] at hw_sq ⊢; linarith
  · have h2p : 0 < (c * w.1 2) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hc.ne' h2)
    linarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]

lemma sphereLatStretch_mem_sphere {c : ℝ} (hc : 0 < c) (w : SphereS2) :
    sphereLatStretch c w.1 ∈ SphereS2 := by
  have hp : 0 < w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2 := sphereLatStretch_rad_pos hc
  have hd : 0 < Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2) := Real.sqrt_pos.mpr hp
  have hsq : Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2) ^ 2 =
      w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2 := Real.sq_sqrt hp.le
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [sphereLatStretch, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  set d := Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2)
  have hsum : (w.1 0 / d) ^ 2 + (w.1 1 / d) ^ 2 + (c * w.1 2 / d) ^ 2 = 1 := by
    field_simp [hd.ne']; rw [hsq]; ring
  rw [hsum, Real.sqrt_one]

lemma sphereLatStretch_comp_inv {c : ℝ} (hc : 0 < c) (w : SphereS2) :
    sphereLatStretch c⁻¹ (sphereLatStretch c w.1) = w.1 := by
  have hp : 0 < w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2 := sphereLatStretch_rad_pos hc
  have hd : 0 < Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2) := Real.sqrt_pos.mpr hp
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  set d := Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2)
  have hinner : (w.1 0 / d) ^ 2 + (w.1 1 / d) ^ 2 + (c⁻¹ * (c * w.1 2 / d)) ^ 2 = (1 / d) ^ 2 := by
    field_simp [hd.ne', hc.ne']; linarith
  have hsqrt : Real.sqrt ((w.1 0 / d) ^ 2 + (w.1 1 / d) ^ 2 + (c⁻¹ * (c * w.1 2 / d)) ^ 2) = 1 / d := by
    rw [hinner, Real.sqrt_sq (by positivity)]
  refine PiLp.ext fun i => ?_
  match i with
  | 0 =>
    simp only [sphereLatStretch, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    change (w.1 0 / d) / Real.sqrt ((w.1 0 / d) ^ 2 + (w.1 1 / d) ^ 2 + (c⁻¹ * (c * w.1 2 / d)) ^ 2) = w.1 0
    rw [hsqrt]; field_simp [hd.ne']
  | 1 =>
    simp only [sphereLatStretch, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    change (w.1 1 / d) / Real.sqrt ((w.1 0 / d) ^ 2 + (w.1 1 / d) ^ 2 + (c⁻¹ * (c * w.1 2 / d)) ^ 2) = w.1 1
    rw [hsqrt]; field_simp [hd.ne']
  | 2 =>
    simp only [sphereLatStretch, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    change (c⁻¹ * (c * w.1 2 / d)) / Real.sqrt ((w.1 0 / d) ^ 2 + (w.1 1 / d) ^ 2 + (c⁻¹ * (c * w.1 2 / d)) ^ 2) = w.1 2
    rw [hsqrt]; field_simp [hd.ne', hc.ne']

lemma contDiffAt_sphereLatStretch {c : ℝ} (hc : 0 < c) (w : SphereS2) :
    ContDiffAt ℝ ∞ (sphereLatStretch c) w.1 := by
  have hc_proj : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun x : Euc 3 => x j) w.1 := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hp : 0 < w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2 := sphereLatStretch_rad_pos hc
  have hd : ContDiffAt ℝ ∞ (fun x : Euc 3 => Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + (c * x 2) ^ 2)) w.1 :=
    ((((hc_proj 0).pow 2).add ((hc_proj 1).pow 2)).add ((contDiffAt_const.mul (hc_proj 2)).pow 2)).sqrt hp.ne'
  have hd_ne : Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2 + (c * w.1 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 =>
      ![x 0 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + (c * x 2) ^ 2),
        x 1 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + (c * x 2) ^ 2),
        c * x 2 / Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + (c * x 2) ^ 2)]) w.1 :=
    contDiffAt_pi.mpr fun i => match i with
      | 0 => (hc_proj 0).div hd hd_ne
      | 1 => (hc_proj 1).div hd hd_ne
      | 2 => (contDiffAt_const.mul (hc_proj 2)).div hd hd_ne
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w.1 hpi

/-- **Orientation-Preserving Smooth `S²` Diffeomorphism Bundle (`SmoothS2Diffeo`)**:
Packages a smooth diffeomorphism `Φ : S² → S²` (smooth on a neighborhood of `S²` in `Euc 3`),
its smooth inverse `Φ_inv`, and local orientation-preserving stereographic conjugates `τ`! -/
structure SmoothS2Diffeo where
  toFun : Euc 3 → Euc 3
  invFun : Euc 3 → Euc 3
  mem_sphere : ∀ w : SphereS2, toFun w.1 ∈ SphereS2
  inv_mem_sphere : ∀ w : SphereS2, invFun w.1 ∈ SphereS2
  left_inv : ∀ w : SphereS2, invFun (toFun w.1) = w.1
  right_inv : ∀ w : SphereS2, toFun (invFun w.1) = w.1
  contDiffAt_toFun : ∀ w : SphereS2, ContDiffAt ℝ ∞ toFun w.1
  contDiffAt_invFun : ∀ w : SphereS2, ContDiffAt ℝ ∞ invFun w.1
  local_pos_diffeo : ∀ w₀ : SphereS2,
    let w₁ : SphereS2 := ⟨toFun w₀.1, mem_sphere w₀⟩
    ∃ τ : Euc 2 → Euc 2,
      τ (sphereLocalCoord4D w₀) = sphereLocalCoord4D w₁ ∧
      ContDiffAt ℝ ∞ τ (sphereLocalCoord4D w₀) ∧
      0 < LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w₀)).toLinearMap ∧
      (∀ᶠ u in 𝓝 (sphereLocalCoord4D w₀), toFun (sphereLocalParam4D w₀ u) = sphereLocalParam4D w₁ (τ u))

def SmoothS2Diffeo.toHomeomorph (Φ : SmoothS2Diffeo) : SphereS2 ≃ₜ SphereS2 where
  toFun := fun w => ⟨Φ.toFun w.1, Φ.mem_sphere w⟩
  invFun := fun w => ⟨Φ.invFun w.1, Φ.inv_mem_sphere w⟩
  left_inv := fun w => Subtype.ext (Φ.left_inv w)
  right_inv := fun w => Subtype.ext (Φ.right_inv w)
  continuous_toFun := Continuous.subtype_mk
    (continuous_iff_continuousAt.mpr fun w =>
      (Φ.contDiffAt_toFun w).continuousAt.comp continuous_subtype_val.continuousAt) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_iff_continuousAt.mpr fun w =>
      (Φ.contDiffAt_invFun w).continuousAt.comp continuous_subtype_val.continuousAt) _

/-- Reparametrize an `AnnularCInfFramedSphere` by an orientation-preserving `SmoothS2Diffeo`! -/
def AnnularCInfFramedSphere.reparamS2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (Φ : SmoothS2Diffeo) :
    AnnularCInfFramedSphere M K where
  framing :=
    { toFun := fun p => g.framing (Φ.toHomeomorph p.1, p.2)
      continuous_toFun := g.framing.continuous.comp
        ((Φ.toHomeomorph.continuous.comp continuous_fst).prodMk continuous_snd) }
  disjoint_K := g.disjoint_K.mono_left
    (by rintro _ ⟨⟨w, v⟩, rfl⟩; exact ⟨(Φ.toHomeomorph w, v), rfl⟩)
  locally_injective := fun p => by
    obtain ⟨U, hU, hU_inj⟩ := g.locally_injective (Φ.toHomeomorph p.1, p.2)
    let ψ : SphereS2 × ClosedD2 ≃ₜ SphereS2 × ClosedD2 :=
      Φ.toHomeomorph.prodCongr (Homeomorph.refl ClosedD2)
    exact ⟨ψ ⁻¹' U, ψ.continuous.continuousAt.preimage_mem_nhds hU,
      fun a ha b hb hEq => ψ.injective (hU_inj ha hb hEq)⟩
  extMap := fun p => g.extMap (Φ.toFun (unitVec3 p.1), p.2)
  contMDiffOn_extMap := fun p hp => by
    have hu_mem : unitVec3 p.1 ∈ SphereS2 := unitVec3_mem_sphere hp.1
    have hΦu_mem : Φ.toFun (unitVec3 p.1) ∈ SphereS2 := Φ.mem_sphere ⟨unitVec3 p.1, hu_mem⟩
    have hΦu_ne : Φ.toFun (unitVec3 p.1) ≠ 0 := fun h0 => by
      have h1 := mem_sphere_zero_iff_norm.mp hΦu_mem; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hcomp_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => (Φ.toFun (unitVec3 q.1), q.2)) p :=
      ((Φ.contDiffAt_toFun ⟨unitVec3 p.1, hu_mem⟩).comp p
        ((contDiffAt_unitVec3 hp.1).comp p contDiffAt_fst)).prodMk contDiffAt_snd
    have hg_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ g.extMap (Φ.toFun (unitVec3 p.1), p.2) :=
      g.contMDiffOn_extMap.contMDiffAt (isOpen_annularSphereDomain.mem_nhds ⟨hΦu_ne, trivial⟩)
    exact (hg_at.comp p hcomp_cd.contMDiffAt).contMDiffWithinAt
  extMap_eq := fun x v => by
    change g.extMap (Φ.toFun (unitVec3 x.1), v.1) = g.framing (Φ.toHomeomorph x, v)
    rw [unitVec3_of_mem_sphere x.2]; exact g.extMap_eq (Φ.toHomeomorph x) v

lemma AnnularCInfFramedSphere.reparamS2_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (Φ : SmoothS2Diffeo) (w : SphereS2) :
    (g.reparamS2 Φ).core w = g.core (Φ.toHomeomorph w) := rfl

lemma AnnularCInfFramedSphere.reparamS2_range_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (Φ : SmoothS2Diffeo) :
    Set.range (g.reparamS2 Φ).core = Set.range g.core := by
  ext m; constructor
  · rintro ⟨w, rfl⟩; exact ⟨Φ.toHomeomorph w, rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨Φ.toHomeomorph.symm w, by rw [reparamS2_core, Φ.toHomeomorph.apply_symm_apply]⟩

lemma AnnularCInfFramedSphere.reparamS2_range_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (Φ : SmoothS2Diffeo) :
    Set.range (g.reparamS2 Φ).framing = Set.range g.framing := by
  ext m; constructor
  · rintro ⟨⟨w, v⟩, rfl⟩; exact ⟨(Φ.toHomeomorph w, v), rfl⟩
  · rintro ⟨⟨w, v⟩, rfl⟩
    exact ⟨(Φ.toHomeomorph.symm w, v), by
      change g.framing (Φ.toHomeomorph (Φ.toHomeomorph.symm w), v) = _
      rw [Φ.toHomeomorph.apply_symm_apply]⟩

private def euc4ToEuc2ProdCLE_s3m : Euc4 ≃L[ℝ] Euc 2 × Euc 2 :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun _ _ => Prod.ext
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
     map_smul' := fun _ _ => Prod.ext
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl) } :
    Euc4 ≃ₗ[ℝ] Euc 2 × Euc 2).toContinuousLinearEquiv

lemma AnnularCInfFramedSphere.reparamS2_bijective_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K) (Φ : SmoothS2Diffeo)
    (hbij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ annularSphereLocalFramedMap4D g x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g.reparamS2 Φ).framing (x, v)) ∘ annularSphereLocalFramedMap4D (g.reparamS2 Φ) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let x₁ : SphereS2 := Φ.toHomeomorph x
  obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := Φ.local_pos_diffeo x
  let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (τ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  have hT_pt : T z₀ = euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1) := by
    dsimp only [T, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hτ_pt]; rfl
  have hev : (chartAt Euc4 ((g.reparamS2 Φ).framing (x, v)) ∘ annularSphereLocalFramedMap4D (g.reparamS2 Φ) x) =ᶠ[𝓝 z₀]
      ((chartAt Euc4 (g.framing (x₁, v)) ∘ annularSphereLocalFramedMap4D g x₁) ∘ T) := by
    have hpre : ∀ᶠ z in 𝓝 z₀, Φ.toFun (sphereLocalParam4D x (euc4ToEuc2Prod z).1) =
        sphereLocalParam4D x₁ (τ (euc4ToEuc2Prod z).1) := by
      have hcont : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
        continuous_fst.comp euc4ToEuc2ProdCLE_s3m.continuous
      have hval : (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D x := by
        dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact hcont.continuousAt.eventually (hval ▸ hτ_ev)
    filter_upwards [hpre] with z hz
    change chartAt Euc4 (g.framing (x₁, v))
        (g.extMap (Φ.toFun (unitVec3 (sphereLocalParam4D x (euc4ToEuc2Prod z).1)), (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (g.framing (x₁, v))
        (g.extMap (sphereLocalParam4D x₁ (euc4ToEuc2Prod (T z)).1, (euc4ToEuc2Prod (T z)).2))
    rw [unitVec3_of_mem_sphere (sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1), hz]
    dsimp only [T]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hT_diff : DifferentiableAt ℝ T z₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun z : Euc4 => τ (euc4ToEuc2Prod z).1) z₀ :=
      ContDiffAt.comp (g := τ) z₀ (by simpa [z₀] using hτ_cd : ContDiffAt ℝ ∞ τ (euc4ToEuc2Prod z₀).1)
        (contDiff_fst.comp euc4ToEuc2ProdCLE_s3m.contDiff).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) z₀ :=
      (contDiff_snd.comp euc4ToEuc2ProdCLE_s3m.contDiff).contDiffAt
    exact (euc4ToEuc2ProdCLE_s3m.symm.contDiff.contDiffAt.comp z₀ (h1.prodMk h2)).differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ
      (chartAt Euc4 (g.framing (x₁, v)) ∘ annularSphereLocalFramedMap4D g x₁) (T z₀) := by
    rw [hT_pt]
    have hmd := (contMDiff_annularSphereLocalFramedMap4D g x₁).contMDiffAt
      (x := euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1))
    have hpt : annularSphereLocalFramedMap4D g x₁ (euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1)) = g.framing (x₁, v) := by
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact g.extMap_eq x₁ v
    have hsrc : annularSphereLocalFramedMap4D g x₁ (euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1)) ∈
        (chartAt Euc4 (g.framing (x₁, v))).source := by
      rw [hpt]; exact mem_chart_source Euc4 _
    have hc := (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g.framing (x₁, v)))).contMDiffAt
      ((chartAt Euc4 (g.framing (x₁, v))).open_source.mem_nhds hsrc)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hmd)).differentiableAt (by simp)
  have hT_bij : Function.Bijective (fderiv ℝ T z₀) := by
    have hLτ : Function.Bijective (fderiv ℝ τ (sphereLocalCoord4D x)) := by
      have hu : IsUnit ((fderiv ℝ τ (sphereLocalCoord4D x)).toLinearMap : Module.End ℝ (Euc 2)) :=
        (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hτ_det.ne')
      let invL : Euc 2 →ₗ[ℝ] Euc 2 := (hu.unit⁻¹ : (Module.End ℝ (Euc 2))ˣ).val
      have hmul : invL.comp (fderiv ℝ τ (sphereLocalCoord4D x)).toLinearMap = LinearMap.id := hu.unit.inv_mul
      have hinj : Function.Injective (fderiv ℝ τ (sphereLocalCoord4D x)) := fun a b hab => by
        have h1 := congrArg invL hab
        have ha : invL (fderiv ℝ τ (sphereLocalCoord4D x) a) = a := LinearMap.congr_fun hmul a
        have hb : invL (fderiv ℝ τ (sphereLocalCoord4D x) b) = b := LinearMap.congr_fun hmul b
        exact ha.symm.trans (h1.trans hb)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hfd_T : HasFDerivAt T
        (euc4ToEuc2ProdCLE_s3m.symm.toContinuousLinearMap.comp
          (((fderiv ℝ τ (sphereLocalCoord4D x)).comp
            ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3m.toContinuousLinearMap)).prod
           ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3m.toContinuousLinearMap))) z₀ := by
      have h1 : HasFDerivAt (fun z : Euc4 => τ (euc4ToEuc2Prod z).1)
          ((fderiv ℝ τ (sphereLocalCoord4D x)).comp
            ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3m.toContinuousLinearMap)) z₀ := by
        have hτf : HasFDerivAt τ (fderiv ℝ τ (sphereLocalCoord4D x)) (euc4ToEuc2Prod z₀).1 := by
          rw [show (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D x by dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
          exact (hτ_cd.differentiableAt (by simp)).hasFDerivAt
        exact hτf.comp z₀ ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3m.toContinuousLinearMap).hasFDerivAt
      have h2 : HasFDerivAt (fun z : Euc4 => (euc4ToEuc2Prod z).2)
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3m.toContinuousLinearMap) z₀ :=
        ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2ProdCLE_s3m.toContinuousLinearMap).hasFDerivAt
      exact euc4ToEuc2ProdCLE_s3m.symm.hasFDerivAt.comp z₀ (h1.prodMk h2)
    rw [hfd_T.fderiv]
    refine euc4ToEuc2ProdCLE_s3m.symm.bijective.comp ?_
    have hprod_bij : Function.Bijective (fun p : Euc 2 × Euc 2 => (fderiv ℝ τ (sphereLocalCoord4D x) p.1, p.2)) :=
      ⟨fun a b hab => by
         dsimp only at hab
         have h1 : fderiv ℝ τ (sphereLocalCoord4D x) a.1 = fderiv ℝ τ (sphereLocalCoord4D x) b.1 :=
           (Prod.mk.inj hab).1
         have h2 : a.2 = b.2 := (Prod.mk.inj hab).2
         exact Prod.ext (hLτ.1 h1) h2,
       fun y => by obtain ⟨a, ha⟩ := hLτ.2 y.1; exact ⟨(a, y.2), Prod.ext ha rfl⟩⟩
    exact hprod_bij.comp euc4ToEuc2ProdCLE_s3m.bijective
  rw [hev.fderiv_eq, fderiv_comp z₀ hg_diff hT_diff, hT_pt]
  exact (hbij x₁ v).comp hT_bij

theorem manifoldTransverseSign4D_annular_reparamS2_right
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M}
    (f : Euc 2 → M) (g : AnnularCInfFramedSphere M K) (Φ : SmoothS2Diffeo)
    (x₀ : Euc 2) (y : SphereS2) (hhit : f x₀ = g.core (Φ.toHomeomorph y)) :
    manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D (g.reparamS2 Φ) y) x₀ (sphereLocalCoord4D y) =
      manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D g (Φ.toHomeomorph y)) x₀
        (sphereLocalCoord4D (Φ.toHomeomorph y)) := by
  let y₁ := Φ.toHomeomorph y
  obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := Φ.local_pos_diffeo y
  let e := chartAt Euc4 (f x₀)
  unfold manifoldTransverseSign4D; dsimp only; congr 1
  have hev : (e ∘ annularSphereLocalCoreMap4D (g.reparamS2 Φ) y) =ᶠ[𝓝 (sphereLocalCoord4D y)]
      ((e ∘ annularSphereLocalCoreMap4D g y₁) ∘ τ) := by
    filter_upwards [hτ_ev] with u hu
    change e (g.extMap (Φ.toFun (unitVec3 (sphereLocalParam4D y u)), 0)) =
      e (g.extMap (sphereLocalParam4D y₁ (τ u), 0))
    rw [unitVec3_of_mem_sphere (sphereLocalParam4D_mem_sphere y u), hu]; rfl
  have hts1 : transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ f)
      (e ∘ annularSphereLocalCoreMap4D (g.reparamS2 Φ) y) x₀ (sphereLocalCoord4D y) =
      transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ f)
      ((e ∘ annularSphereLocalCoreMap4D g y₁) ∘ τ) x₀ (sphereLocalCoord4D y) := by
    unfold transverseSign transverseDiffMap; rw [hev.fderiv_eq]
  rw [hts1]
  have hg_diff : DifferentiableAt ℝ (e ∘ annularSphereLocalCoreMap4D g y₁) (τ (sphereLocalCoord4D y)) := by
    rw [hτ_pt]
    have hmd := (contMDiff_annularSphereLocalCoreMap4D g y₁).contMDiffAt (x := sphereLocalCoord4D y₁)
    have hsrc : annularSphereLocalCoreMap4D g y₁ (sphereLocalCoord4D y₁) ∈ e.source := by
      rw [annularSphereLocalCoreMap4D_apply_coord, ← hhit]; exact mem_chart_source Euc4 _
    have hc := (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f x₀))).contMDiffAt
      (e.open_source.mem_nhds hsrc)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hmd)).differentiableAt (by simp)
  rw [transverseSign_comp_diffeo_right_a5d hg_diff (hτ_cd.differentiableAt (by simp)),
    ite_eq_left hτ_det, one_mul, hτ_pt]; rfl

end Part1SphereReparams

/-! ## Part 2 — Smooth-Across-`r = 1` Caps (`smoothSouthCapDisk`, `smoothNorthCapDiskL`, `smoothSouthCapDiskL`) -/

section Part2SmoothCaps

/-- Smooth latitude profile `smoothSouthCapLat t` (`t = r² ∈ [0, 9)`):
- equals `-1 + t / 4` on `t ≤ 3/4` (polynomial near `t = 0`!),
- equals `-3/4 + (1/2) √(√t - 3/4)` on `t ≥ 7/8` (matching `doubleCapLatNorth` identically on `r ∈ [√(7/8), 3)`!),
- strictly increasing and `ContDiffOn ℝ ∞` on `(-∞, 9)`! -/
def smoothSouthCapLat (t : ℝ) : ℝ :=
  if t ≤ 5 / 8 then -1 + t / 4
  else (1 - Real.smoothTransition (8 * (t - 3 / 4))) * (-1 + t / 4) +
    Real.smoothTransition (8 * (t - 3 / 4)) * (-3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt t - 3 / 4))

lemma smoothSouthCapLat_of_le {t : ℝ} (ht : t ≤ 3 / 4) : smoothSouthCapLat t = -1 + t / 4 := by
  unfold smoothSouthCapLat; split_ifs with h
  · rfl
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma smoothSouthCapLat_of_ge {t : ℝ} (ht : 7 / 8 ≤ t) :
    smoothSouthCapLat t = -3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt t - 3 / 4) := by
  unfold smoothSouthCapLat; split_ifs with h
  · linarith
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma smoothSouthCapLat_zero : smoothSouthCapLat 0 = -1 := by
  rw [smoothSouthCapLat_of_le (by norm_num)]; norm_num

lemma smoothSouthCapLat_one : smoothSouthCapLat 1 = -1 / 2 := by
  rw [smoothSouthCapLat_of_ge (by norm_num), Real.sqrt_one]
  have : Real.sqrt (1 - 3 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; norm_num

lemma smoothSouthCapLat_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    -1 ≤ smoothSouthCapLat t ∧ smoothSouthCapLat t < 0 ∧
      (0 < t → -1 < smoothSouthCapLat t) := by
  by_cases h1 : t ≤ 3 / 4
  · rw [smoothSouthCapLat_of_le h1]; refine ⟨by linarith, by linarith, fun hp => by linarith⟩
  · push Not at h1
    have hgt58 : ¬ (t ≤ 5 / 8) := by linarith
    have hst : (3 / 4 : ℝ) < Real.sqrt t := by
      rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by
        rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hst3 : Real.sqrt t < 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt ht0 ht9
    have hr_pos : 0 < Real.sqrt (Real.sqrt t - 3 / 4) := Real.sqrt_pos.mpr (by linarith)
    have hr_lt : Real.sqrt (Real.sqrt t - 3 / 4) < 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hφ0 : 0 ≤ Real.smoothTransition (8 * (t - 3 / 4)) := Real.smoothTransition.nonneg _
    have hφ1 : Real.smoothTransition (8 * (t - 3 / 4)) ≤ 1 := Real.smoothTransition.le_one _
    unfold smoothSouthCapLat; rw [ite_eq_right hgt58]
    by_cases h78 : 7 / 8 ≤ t
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]
      refine ⟨by linarith, by linarith, fun _ => by linarith⟩
    · push Not at h78
      have hℓ_lo : -1 < -1 + t / 4 := by linarith
      have hℓ_hi : -1 + t / 4 < 0 := by linarith
      have hg_lo : -1 < -3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt t - 3 / 4) := by linarith
      have hg_hi : -3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt t - 3 / 4) < 0 := by linarith
      refine ⟨by nlinarith, by nlinarith, fun _ => by nlinarith⟩

lemma contDiffAt_smoothSouthCapLat {t : ℝ} (ht9 : t < 9) :
    ContDiffAt ℝ ∞ smoothSouthCapLat t := by
  by_cases h : t < 3 / 4
  · have hev : smoothSouthCapLat =ᶠ[𝓝 t] fun s => -1 + s / 4 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact smoothSouthCapLat_of_le (mem_Iio.mp hs).le
    exact (contDiffAt_const.add (contDiffAt_id.div_const 4)).congr_of_eventuallyEq hev
  · push Not at h
    have hev : smoothSouthCapLat =ᶠ[𝓝 t] fun s =>
        (1 - Real.smoothTransition (8 * (s - 3 / 4))) * (-1 + s / 4) +
          Real.smoothTransition (8 * (s - 3 / 4)) * (-3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt s - 3 / 4)) := by
      filter_upwards [Ioi_mem_nhds (show (5 / 8 : ℝ) < t by linarith)] with s hs
      have hgt : ¬ (s ≤ 5 / 8) := not_le.mpr (mem_Ioi.mp hs)
      unfold smoothSouthCapLat; exact ite_eq_right hgt
    have hst : (3 / 4 : ℝ) < Real.sqrt t := by
      rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by
        rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hφ : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (8 * (s - 3 / 4))) t :=
      Real.smoothTransition.contDiff.contDiffAt.comp t
        (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
    have hsq1 : ContDiffAt ℝ ∞ Real.sqrt t := contDiffAt_id.sqrt (by change t ≠ 0; linarith)
    have hsq2 : ContDiffAt ℝ ∞ (fun s : ℝ => Real.sqrt (Real.sqrt s - 3 / 4)) t :=
      (hsq1.sub contDiffAt_const).sqrt (by linarith)
    have hcd : ContDiffAt ℝ ∞ (fun s : ℝ =>
        (1 - Real.smoothTransition (8 * (s - 3 / 4))) * (-1 + s / 4) +
          Real.smoothTransition (8 * (s - 3 / 4)) * (-3 / 4 + (1 / 2) * Real.sqrt (Real.sqrt s - 3 / 4))) t :=
      ((contDiffAt_const.sub hφ).mul (contDiffAt_const.add (contDiffAt_id.div_const 4))).add
        (hφ.mul (contDiffAt_const.add (contDiffAt_const.mul hsq2)))
    exact hcd.congr_of_eventuallyEq hev

/-- Smooth radial horizontal factor for `smoothSouthCapDisk`: equals `√(1/2 - t/16)` for `t ≤ 3/4`
and `√((1 - smoothSouthCapLat t²) / t)` for `t > 5/8`. Strictly positive and `C^∞` on `(-∞, 9)`! -/
def smoothSouthCapScale (t : ℝ) : ℝ :=
  if t ≤ 5 / 8 then Real.sqrt (1 / 2 - t / 16)
  else Real.sqrt ((1 - smoothSouthCapLat t ^ 2) / t)

lemma smoothSouthCapScale_of_le {t : ℝ} (ht : t ≤ 3 / 4) :
    smoothSouthCapScale t = Real.sqrt (1 / 2 - t / 16) := by
  unfold smoothSouthCapScale; split_ifs with h
  · rfl
  · rw [smoothSouthCapLat_of_le ht]
    congr 1; have ht_ne : t ≠ 0 := by linarith
    field_simp [ht_ne]; ring

lemma smoothSouthCapScale_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < smoothSouthCapScale t := by
  by_cases h : t ≤ 3 / 4
  · rw [smoothSouthCapScale_of_le h]; exact Real.sqrt_pos.mpr (by linarith)
  · push Not at h
    unfold smoothSouthCapScale; rw [ite_eq_right (by linarith)]
    have hb := smoothSouthCapLat_bounds ht0 ht9
    have hlo : -1 < smoothSouthCapLat t := hb.2.2 (by linarith)
    have hhi : smoothSouthCapLat t < 0 := hb.2.1
    exact Real.sqrt_pos.mpr (div_pos (by nlinarith) (by linarith))

lemma smoothSouthCapScale_sq {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    smoothSouthCapScale t ^ 2 * t = 1 - smoothSouthCapLat t ^ 2 := by
  by_cases h : t ≤ 3 / 4
  · rw [smoothSouthCapScale_of_le h, smoothSouthCapLat_of_le h, Real.sq_sqrt (by linarith)]; ring
  · push Not at h
    unfold smoothSouthCapScale; rw [ite_eq_right (by linarith)]
    have hb := smoothSouthCapLat_bounds ht0 ht9
    have hlo : -1 < smoothSouthCapLat t := hb.2.2 (by linarith)
    have hhi : smoothSouthCapLat t < 0 := hb.2.1
    rw [Real.sq_sqrt (div_nonneg (by nlinarith) (by linarith)), div_mul_cancel₀ _ (by linarith)]

lemma contDiffAt_smoothSouthCapScale {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    ContDiffAt ℝ ∞ smoothSouthCapScale t := by
  by_cases h : t < 3 / 4
  · have hev : smoothSouthCapScale =ᶠ[𝓝 t] fun s => Real.sqrt (1 / 2 - s / 16) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact smoothSouthCapScale_of_le (mem_Iio.mp hs).le
    exact ((contDiffAt_const.sub (contDiffAt_id.div_const 16)).sqrt (by change 1 / 2 - t / 16 ≠ 0; linarith)).congr_of_eventuallyEq hev
  · push Not at h
    have hev : smoothSouthCapScale =ᶠ[𝓝 t] fun s => Real.sqrt ((1 - smoothSouthCapLat s ^ 2) / s) := by
      filter_upwards [Ioi_mem_nhds (show (5 / 8 : ℝ) < t by linarith)] with s hs
      unfold smoothSouthCapScale; exact ite_eq_right (not_le.mpr (mem_Ioi.mp hs))
    have hb := smoothSouthCapLat_bounds ht0 ht9
    have hlo : -1 < smoothSouthCapLat t := hb.2.2 (by linarith)
    have hhi : smoothSouthCapLat t < 0 := hb.2.1
    have hq : ContDiffAt ℝ ∞ (fun s : ℝ => (1 - smoothSouthCapLat s ^ 2) / s) t :=
      (contDiffAt_const.sub ((contDiffAt_smoothSouthCapLat ht9).pow 2)).div contDiffAt_id (by linarith)
    exact (hq.sqrt (div_pos (by nlinarith) (by linarith)).ne').congr_of_eventuallyEq hev

/-- Smooth-across-`r = 1` southern spherical cap map `smoothSouthCapDisk : Euc 2 → Euc 3`,
`C^∞` on `{‖w‖ < 3}`, sending `0 ↦ southPoleS2` and matching `doubleCapNorth` identically on `1 ≤ ‖w‖ < 3`! -/
def smoothSouthCapDisk (w : Euc 2) : Euc 3 :=
  let t := w 0 ^ 2 + w 1 ^ 2
  WithLp.toLp 2 ![smoothSouthCapScale t * w 0, smoothSouthCapScale t * w 1, smoothSouthCapLat t]

lemma smoothSouthCapDisk_zero : smoothSouthCapDisk 0 = southPoleS2.1 := by
  refine PiLp.ext fun i => match i with
    | 0 => by simp [smoothSouthCapDisk, southPoleS2]
    | 1 => by simp [smoothSouthCapDisk, southPoleS2]
    | 2 => by simp [smoothSouthCapDisk, southPoleS2, smoothSouthCapLat_zero]

lemma smoothSouthCapDisk_mem_sphere {w : Euc 2} (hw : ‖w‖ < 3) :
    smoothSouthCapDisk w ∈ SphereS2 := by
  have ht_eq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have ht0 : 0 ≤ w 0 ^ 2 + w 1 ^ 2 := by positivity
  have ht9 : w 0 ^ 2 + w 1 ^ 2 < 9 := by rw [ht_eq]; nlinarith [norm_nonneg w]
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [smoothSouthCapDisk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsum : (smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) * w 0) ^ 2 +
      (smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) * w 1) ^ 2 +
      smoothSouthCapLat (w 0 ^ 2 + w 1 ^ 2) ^ 2 = 1 := by
    have hfac : (smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) * w 0) ^ 2 +
        (smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) * w 1) ^ 2 =
        smoothSouthCapScale (w 0 ^ 2 + w 1 ^ 2) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by ring
    rw [hfac, smoothSouthCapScale_sq ht0 ht9]; ring
  rw [hsum, Real.sqrt_one]

lemma smoothSouthCapDisk_mem_sphere_closedD2 (w : ClosedD2) :
    smoothSouthCapDisk w.1 ∈ SphereS2 :=
  smoothSouthCapDisk_mem_sphere (lt_of_le_of_lt (mem_closedBall_zero_iff.mp w.2) (by norm_num))

lemma contDiffAt_smoothSouthCapDisk {w : Euc 2} (hw : ‖w‖ < 3) :
    ContDiffAt ℝ ∞ smoothSouthCapDisk w := by
  have ht_eq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have ht0 : 0 ≤ w 0 ^ 2 + w 1 ^ 2 := by positivity
  have ht9 : w 0 ^ 2 + w 1 ^ 2 < 9 := by rw [ht_eq]; nlinarith [norm_nonneg w]
  have hc : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun x : Euc 2 => x j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have ht_cd : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0 ^ 2 + x 1 ^ 2) w :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have hsc : ContDiffAt ℝ ∞ (fun x : Euc 2 => smoothSouthCapScale (x 0 ^ 2 + x 1 ^ 2)) w :=
    ContDiffAt.comp (g := smoothSouthCapScale) w (contDiffAt_smoothSouthCapScale ht0 ht9) ht_cd
  have hlat : ContDiffAt ℝ ∞ (fun x : Euc 2 => smoothSouthCapLat (x 0 ^ 2 + x 1 ^ 2)) w :=
    ContDiffAt.comp (g := smoothSouthCapLat) w (contDiffAt_smoothSouthCapLat ht9) ht_cd
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 2 =>
      ![smoothSouthCapScale (x 0 ^ 2 + x 1 ^ 2) * x 0,
        smoothSouthCapScale (x 0 ^ 2 + x 1 ^ 2) * x 1,
        smoothSouthCapLat (x 0 ^ 2 + x 1 ^ 2)]) w :=
    contDiffAt_pi.mpr fun i => match i with
      | 0 => hsc.mul (hc 0) | 1 => hsc.mul (hc 1) | 2 => hlat
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w hpi

/-- Exact agreement of `smoothSouthCapDisk` with `doubleCapNorth` on the ENTIRE collar `9/16 ≤ w.1 2 < 11/16`! -/
lemma smoothSouthCapDisk_eq_doubleCapNorth {w : SphereS2}
    (hlo : 9 / 16 ≤ w.1 2) (hhi : w.1 2 < 11 / 16) :
    let r := neckR (2 * (w.1 2 - 1 / 2))
    let ρ := Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)
    smoothSouthCapDisk (WithLp.toLp 2 ![r * (w.1 0 / ρ), r * (w.1 1 / ρ)]) = doubleCapNorth w.1 := by
  intro r ρ
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
  have h1z : 0 < 1 - w.1 2 ^ 2 := by nlinarith
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_sq : ρ ^ 2 = 1 - w.1 2 ^ 2 := by dsimp only [ρ]; rw [Real.sq_sqrt (by linarith), hw_sq]
  have hr_ge : 1 ≤ r := by dsimp only [r, neckR]; nlinarith
  have hr_lt : r < 3 := by dsimp only [r, neckR]; nlinarith
  have ht_eq : (r * (w.1 0 / ρ)) ^ 2 + (r * (w.1 1 / ρ)) ^ 2 = r ^ 2 := by
    have h1 : (r * (w.1 0 / ρ)) ^ 2 + (r * (w.1 1 / ρ)) ^ 2 = r ^ 2 * ((w.1 0 ^ 2 + w.1 1 ^ 2) / ρ ^ 2) := by ring
    rw [h1, hw_sq, hρ_sq, div_self h1z.ne', mul_one]
  have hr_sub : r - 3 / 4 = (4 * (2 * (w.1 2 - 1 / 2))) ^ 2 := by dsimp only [r, neckR]; ring
  have hlat_eq : smoothSouthCapLat (r ^ 2) = doubleCapLatNorth (w.1 2) := by
    rw [smoothSouthCapLat_of_ge (by nlinarith), Real.sqrt_sq (by linarith), hr_sub,
      Real.sqrt_sq (by linarith), doubleCapLatNorth_of_le hhi.le]; ring
  have hsc_eq : smoothSouthCapScale (r ^ 2) * r / ρ = doubleCapScaleNorth (w.1 2) := by
    have hsc_lt : ¬ (r ^ 2 ≤ 5 / 8) := by nlinarith
    have h78 : ¬ (7 / 8 ≤ w.1 2) := by linarith
    have hnum_nn : 0 ≤ 1 - doubleCapLatNorth (w.1 2) ^ 2 := by
      rw [doubleCapLatNorth_of_le hhi.le]; nlinarith
    have h1 : smoothSouthCapScale (r ^ 2) = Real.sqrt (1 - doubleCapLatNorth (w.1 2) ^ 2) / r := by
      unfold smoothSouthCapScale; rw [ite_eq_right hsc_lt, hlat_eq, Real.sqrt_div hnum_nn, Real.sqrt_sq (by linarith)]
    have h2 : doubleCapScaleNorth (w.1 2) = Real.sqrt (1 - doubleCapLatNorth (w.1 2) ^ 2) / ρ := by
      unfold doubleCapScaleNorth; rw [ite_eq_right h78, Real.sqrt_div hnum_nn]
      congr 1; dsimp only [ρ]; rw [hw_sq]
    rw [h1, h2, div_mul_cancel₀ _ (by linarith)]
  refine PiLp.ext fun i => ?_
  match i with
  | 0 =>
    simp only [smoothSouthCapDisk, doubleCapNorth, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ht_eq, ← hsc_eq]; ring
  | 1 =>
    simp only [smoothSouthCapDisk, doubleCapNorth, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ht_eq, ← hsc_eq]; ring
  | 2 =>
    simp only [smoothSouthCapDisk, doubleCapNorth, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [ht_eq, hlat_eq]

/-- Smooth latitude profile `smoothNorthCapLatL t` (`t = r² ∈ [0, 9)`):
- equals `1 - t / 32` on `t ≤ 3/4` (polynomial near `t = 0`!),
- equals `1 - (1/4) √(√t - 3/4)` on `t ≥ 7/8` (matching `doubleBeltMid` identically on `r ∈ [√(7/8), 3)`!),
- strictly decreasing and `ContDiffOn ℝ ∞` on `(-∞, 9)`! -/
def smoothNorthCapLatL (t : ℝ) : ℝ :=
  if t ≤ 5 / 8 then 1 - t / 32
  else (1 - Real.smoothTransition (8 * (t - 3 / 4))) * (1 - t / 32) +
    Real.smoothTransition (8 * (t - 3 / 4)) * (1 - (1 / 4) * Real.sqrt (Real.sqrt t - 3 / 4))

lemma smoothNorthCapLatL_of_le {t : ℝ} (ht : t ≤ 3 / 4) : smoothNorthCapLatL t = 1 - t / 32 := by
  unfold smoothNorthCapLatL; split_ifs with h
  · rfl
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma smoothNorthCapLatL_of_ge {t : ℝ} (ht : 7 / 8 ≤ t) :
    smoothNorthCapLatL t = 1 - (1 / 4) * Real.sqrt (Real.sqrt t - 3 / 4) := by
  unfold smoothNorthCapLatL; split_ifs with h
  · linarith
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma smoothNorthCapLatL_zero : smoothNorthCapLatL 0 = 1 := by
  rw [smoothNorthCapLatL_of_le (by norm_num)]; norm_num

lemma smoothNorthCapLatL_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < smoothNorthCapLatL t ∧ smoothNorthCapLatL t ≤ 1 ∧
      (0 < t → smoothNorthCapLatL t < 1) := by
  by_cases h1 : t ≤ 3 / 4
  · rw [smoothNorthCapLatL_of_le h1]; refine ⟨by linarith, by linarith, fun hp => by linarith⟩
  · push Not at h1
    have hst : (3 / 4 : ℝ) < Real.sqrt t := by
      rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by
        rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hst3 : Real.sqrt t < 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt ht0 ht9
    have hr_pos : 0 < Real.sqrt (Real.sqrt t - 3 / 4) := Real.sqrt_pos.mpr (by linarith)
    have hr_lt : Real.sqrt (Real.sqrt t - 3 / 4) < 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
        rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hφ0 : 0 ≤ Real.smoothTransition (8 * (t - 3 / 4)) := Real.smoothTransition.nonneg _
    have hφ1 : Real.smoothTransition (8 * (t - 3 / 4)) ≤ 1 := Real.smoothTransition.le_one _
    unfold smoothNorthCapLatL; rw [ite_eq_right (by linarith)]
    by_cases h78 : 7 / 8 ≤ t
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]
      refine ⟨by linarith, by linarith, fun _ => by linarith⟩
    · push Not at h78
      refine ⟨by nlinarith, by nlinarith, fun _ => by nlinarith⟩

lemma contDiffAt_smoothNorthCapLatL {t : ℝ} (ht9 : t < 9) :
    ContDiffAt ℝ ∞ smoothNorthCapLatL t := by
  by_cases h : t < 3 / 4
  · have hev : smoothNorthCapLatL =ᶠ[𝓝 t] fun s => 1 - s / 32 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact smoothNorthCapLatL_of_le (mem_Iio.mp hs).le
    exact (contDiffAt_const.sub (contDiffAt_id.div_const 32)).congr_of_eventuallyEq hev
  · push Not at h
    have hev : smoothNorthCapLatL =ᶠ[𝓝 t] fun s =>
        (1 - Real.smoothTransition (8 * (s - 3 / 4))) * (1 - s / 32) +
          Real.smoothTransition (8 * (s - 3 / 4)) * (1 - (1 / 4) * Real.sqrt (Real.sqrt s - 3 / 4)) := by
      filter_upwards [Ioi_mem_nhds (show (5 / 8 : ℝ) < t by linarith)] with s hs
      unfold smoothNorthCapLatL; exact ite_eq_right (not_le.mpr (mem_Ioi.mp hs))
    have hst : (3 / 4 : ℝ) < Real.sqrt t := by
      rw [show (3 / 4 : ℝ) = Real.sqrt (9 / 16) by
        rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hφ : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (8 * (s - 3 / 4))) t :=
      Real.smoothTransition.contDiff.contDiffAt.comp t
        (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
    have hsq1 : ContDiffAt ℝ ∞ Real.sqrt t := contDiffAt_id.sqrt (by change t ≠ 0; linarith)
    have hsq2 : ContDiffAt ℝ ∞ (fun s : ℝ => Real.sqrt (Real.sqrt s - 3 / 4)) t :=
      (hsq1.sub contDiffAt_const).sqrt (by linarith)
    have hcd : ContDiffAt ℝ ∞ (fun s : ℝ =>
        (1 - Real.smoothTransition (8 * (s - 3 / 4))) * (1 - s / 32) +
          Real.smoothTransition (8 * (s - 3 / 4)) * (1 - (1 / 4) * Real.sqrt (Real.sqrt s - 3 / 4))) t :=
      ((contDiffAt_const.sub hφ).mul (contDiffAt_const.sub (contDiffAt_id.div_const 32))).add
        (hφ.mul (contDiffAt_const.sub (contDiffAt_const.mul hsq2)))
    exact hcd.congr_of_eventuallyEq hev

/-- Smooth radial horizontal factor for `smoothNorthCapDiskL`: equals `√(1/16 - t/1024)` for `t ≤ 3/4`
and `√((1 - smoothNorthCapLatL t²) / t)` for `t > 5/8`. Strictly positive and `C^∞` on `(-∞, 9)`! -/
def smoothNorthCapScaleL (t : ℝ) : ℝ :=
  if t ≤ 5 / 8 then Real.sqrt (1 / 16 - t / 1024)
  else Real.sqrt ((1 - smoothNorthCapLatL t ^ 2) / t)

lemma smoothNorthCapScaleL_of_le {t : ℝ} (ht : t ≤ 3 / 4) :
    smoothNorthCapScaleL t = Real.sqrt (1 / 16 - t / 1024) := by
  unfold smoothNorthCapScaleL; split_ifs with h
  · rfl
  · rw [smoothNorthCapLatL_of_le ht]
    congr 1; have ht_ne : t ≠ 0 := by linarith
    field_simp [ht_ne]; ring

lemma smoothNorthCapScaleL_sq {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    smoothNorthCapScaleL t ^ 2 * t = 1 - smoothNorthCapLatL t ^ 2 := by
  by_cases h : t ≤ 3 / 4
  · rw [smoothNorthCapScaleL_of_le h, smoothNorthCapLatL_of_le h, Real.sq_sqrt (by linarith)]; ring
  · push Not at h
    unfold smoothNorthCapScaleL; rw [ite_eq_right (by linarith)]
    have hb := smoothNorthCapLatL_bounds ht0 ht9
    have hhi : smoothNorthCapLatL t < 1 := hb.2.2 (by linarith)
    have hlo : 0 < smoothNorthCapLatL t := hb.1
    rw [Real.sq_sqrt (div_nonneg (by nlinarith) (by linarith)), div_mul_cancel₀ _ (by linarith)]

lemma contDiffAt_smoothNorthCapScaleL {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    ContDiffAt ℝ ∞ smoothNorthCapScaleL t := by
  by_cases h : t < 3 / 4
  · have hev : smoothNorthCapScaleL =ᶠ[𝓝 t] fun s => Real.sqrt (1 / 16 - s / 1024) := by
      filter_upwards [Iio_mem_nhds h] with s hs
      exact smoothNorthCapScaleL_of_le (mem_Iio.mp hs).le
    exact ((contDiffAt_const.sub (contDiffAt_id.div_const 1024)).sqrt (by change 1 / 16 - t / 1024 ≠ 0; linarith)).congr_of_eventuallyEq hev
  · push Not at h
    have hev : smoothNorthCapScaleL =ᶠ[𝓝 t] fun s => Real.sqrt ((1 - smoothNorthCapLatL s ^ 2) / s) := by
      filter_upwards [Ioi_mem_nhds (show (5 / 8 : ℝ) < t by linarith)] with s hs
      unfold smoothNorthCapScaleL; exact ite_eq_right (not_le.mpr (mem_Ioi.mp hs))
    have hb := smoothNorthCapLatL_bounds ht0 ht9
    have hhi : smoothNorthCapLatL t < 1 := hb.2.2 (by linarith)
    have hlo : 0 < smoothNorthCapLatL t := hb.1
    have hq : ContDiffAt ℝ ∞ (fun s : ℝ => (1 - smoothNorthCapLatL s ^ 2) / s) t :=
      (contDiffAt_const.sub ((contDiffAt_smoothNorthCapLatL ht9).pow 2)).div contDiffAt_id (by linarith)
    exact (hq.sqrt (div_pos (by nlinarith) (by linarith)).ne').congr_of_eventuallyEq hev

/-- Smooth-across-`r = 1` northern polar cap map of `L`, `C^∞` on `{‖w‖ < 3}`, sending
`0 ↦ northPoleS2` and matching `doubleBeltMid` identically on `1 ≤ ‖w‖ < 3`! -/
def smoothNorthCapDiskL (w : Euc 2) : Euc 3 :=
  let t := w 0 ^ 2 + w 1 ^ 2
  WithLp.toLp 2 ![smoothNorthCapScaleL t * w 0, smoothNorthCapScaleL t * w 1, smoothNorthCapLatL t]

lemma smoothNorthCapDiskL_zero : smoothNorthCapDiskL 0 = northPoleS2.1 := by
  refine PiLp.ext fun i => match i with
    | 0 => by simp [smoothNorthCapDiskL, northPoleS2]
    | 1 => by simp [smoothNorthCapDiskL, northPoleS2]
    | 2 => by simp [smoothNorthCapDiskL, northPoleS2, smoothNorthCapLatL_zero]

lemma smoothNorthCapDiskL_mem_sphere {w : Euc 2} (hw : ‖w‖ < 3) :
    smoothNorthCapDiskL w ∈ SphereS2 := by
  have ht_eq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have ht0 : 0 ≤ w 0 ^ 2 + w 1 ^ 2 := by positivity
  have ht9 : w 0 ^ 2 + w 1 ^ 2 < 9 := by rw [ht_eq]; nlinarith [norm_nonneg w]
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [smoothNorthCapDiskL, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsum : (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 0) ^ 2 +
      (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 1) ^ 2 +
      smoothNorthCapLatL (w 0 ^ 2 + w 1 ^ 2) ^ 2 = 1 := by
    have hfac : (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 0) ^ 2 +
        (smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) * w 1) ^ 2 =
        smoothNorthCapScaleL (w 0 ^ 2 + w 1 ^ 2) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by ring
    rw [hfac, smoothNorthCapScaleL_sq ht0 ht9]; ring
  rw [hsum, Real.sqrt_one]

lemma smoothNorthCapDiskL_mem_sphere_closedD2 (w : ClosedD2) :
    smoothNorthCapDiskL w.1 ∈ SphereS2 :=
  smoothNorthCapDiskL_mem_sphere (lt_of_le_of_lt (mem_closedBall_zero_iff.mp w.2) (by norm_num))

lemma contDiffAt_smoothNorthCapDiskL {w : Euc 2} (hw : ‖w‖ < 3) :
    ContDiffAt ℝ ∞ smoothNorthCapDiskL w := by
  have ht_eq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have ht0 : 0 ≤ w 0 ^ 2 + w 1 ^ 2 := by positivity
  have ht9 : w 0 ^ 2 + w 1 ^ 2 < 9 := by rw [ht_eq]; nlinarith [norm_nonneg w]
  have hc : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun x : Euc 2 => x j) w := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have ht_cd : ContDiffAt ℝ ∞ (fun x : Euc 2 => x 0 ^ 2 + x 1 ^ 2) w :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  have hsc : ContDiffAt ℝ ∞ (fun x : Euc 2 => smoothNorthCapScaleL (x 0 ^ 2 + x 1 ^ 2)) w :=
    ContDiffAt.comp (g := smoothNorthCapScaleL) w (contDiffAt_smoothNorthCapScaleL ht0 ht9) ht_cd
  have hlat : ContDiffAt ℝ ∞ (fun x : Euc 2 => smoothNorthCapLatL (x 0 ^ 2 + x 1 ^ 2)) w :=
    ContDiffAt.comp (g := smoothNorthCapLatL) w (contDiffAt_smoothNorthCapLatL ht9) ht_cd
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 2 =>
      ![smoothNorthCapScaleL (x 0 ^ 2 + x 1 ^ 2) * x 0,
        smoothNorthCapScaleL (x 0 ^ 2 + x 1 ^ 2) * x 1,
        smoothNorthCapLatL (x 0 ^ 2 + x 1 ^ 2)]) w :=
    contDiffAt_pi.mpr fun i => match i with
      | 0 => hsc.mul (hc 0) | 1 => hsc.mul (hc 1) | 2 => hlat
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.contDiffAt.comp w hpi

/-- Exact agreement of `smoothNorthCapDiskL` with `doubleBeltMid` on the ENTIRE collar `5/16 < w.1 2 ≤ 7/16`! -/
lemma smoothNorthCapDiskL_eq_doubleBeltMid {w : SphereS2}
    (hlo : 5 / 16 < w.1 2) (hhi : w.1 2 ≤ 7 / 16) :
    let r := neckR (2 * (w.1 2 - 1 / 2))
    let ρ := Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)
    smoothNorthCapDiskL (WithLp.toLp 2 ![r * (w.1 0 / ρ), r * (w.1 1 / ρ)]) = doubleBeltMid w.1 := by
  intro r ρ
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 = 1 - w.1 2 ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h; linarith
  have h1z : 0 < 1 - w.1 2 ^ 2 := by nlinarith
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_sq : ρ ^ 2 = 1 - w.1 2 ^ 2 := by dsimp only [ρ]; rw [Real.sq_sqrt (by linarith), hw_sq]
  have hr_ge : 1 ≤ r := by dsimp only [r, neckR]; nlinarith
  have ht_eq : (r * (w.1 0 / ρ)) ^ 2 + (r * (w.1 1 / ρ)) ^ 2 = r ^ 2 := by
    have h1 : (r * (w.1 0 / ρ)) ^ 2 + (r * (w.1 1 / ρ)) ^ 2 = r ^ 2 * ((w.1 0 ^ 2 + w.1 1 ^ 2) / ρ ^ 2) := by ring
    rw [h1, hw_sq, hρ_sq, div_self h1z.ne', mul_one]
  have hr_sub : r - 3 / 4 = (-4 * (2 * (w.1 2 - 1 / 2))) ^ 2 := by dsimp only [r, neckR]; ring
  have hlat_eq : smoothNorthCapLatL (r ^ 2) = 2 * w.1 2 := by
    rw [smoothNorthCapLatL_of_ge (by nlinarith), Real.sqrt_sq (by linarith), hr_sub,
      Real.sqrt_sq (by linarith)]; ring
  have hsc_eq : smoothNorthCapScaleL (r ^ 2) * r / ρ = doubleBeltScale (w.1 2) := by
    have hsc_lt : ¬ (r ^ 2 ≤ 5 / 8) := by nlinarith
    have hnum_nn : 0 ≤ 1 - (2 * w.1 2) ^ 2 := by nlinarith
    have h1 : smoothNorthCapScaleL (r ^ 2) = Real.sqrt (1 - (2 * w.1 2) ^ 2) / r := by
      unfold smoothNorthCapScaleL
      rw [ite_eq_right hsc_lt, hlat_eq, Real.sqrt_div hnum_nn, Real.sqrt_sq (by linarith)]
    have h2 : doubleBeltScale (w.1 2) = Real.sqrt (1 - (2 * w.1 2) ^ 2) / ρ := by
      unfold doubleBeltScale
      rw [show (1 - 4 * w.1 2 ^ 2) = 1 - (2 * w.1 2) ^ 2 by ring, Real.sqrt_div hnum_nn]
      congr 1; dsimp only [ρ]; rw [hw_sq]
    rw [h1, h2, div_mul_cancel₀ _ (by linarith)]
  refine PiLp.ext fun i => ?_
  match i with
  | 0 =>
    simp only [smoothNorthCapDiskL, doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ht_eq, ← hsc_eq]; ring
  | 1 =>
    simp only [smoothNorthCapDiskL, doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ht_eq, ← hsc_eq]; ring
  | 2 =>
    simp only [smoothNorthCapDiskL, doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [ht_eq, hlat_eq]

/-- Smooth-across-`r = 1` southern polar cap map of `L`: `reflectZEuc3CLE ∘ smoothNorthCapDiskL`. -/
def smoothSouthCapDiskL (w : Euc 2) : Euc 3 := reflectZEuc3CLE (smoothNorthCapDiskL w)

lemma smoothSouthCapDiskL_zero : smoothSouthCapDiskL 0 = southPoleS2.1 := by
  unfold smoothSouthCapDiskL; rw [smoothNorthCapDiskL_zero]
  refine PiLp.ext fun i => match i with
    | 0 => by simp [reflectZEuc3CLE, northPoleS2, southPoleS2]
    | 1 => by simp [reflectZEuc3CLE, northPoleS2, southPoleS2]
    | 2 => by simp [reflectZEuc3CLE, northPoleS2, southPoleS2]

lemma smoothSouthCapDiskL_mem_sphere {w : Euc 2} (hw : ‖w‖ < 3) :
    smoothSouthCapDiskL w ∈ SphereS2 :=
  (reflectZSphereS2 ⟨smoothNorthCapDiskL w, smoothNorthCapDiskL_mem_sphere hw⟩).2

lemma smoothSouthCapDiskL_mem_sphere_closedD2 (w : ClosedD2) :
    smoothSouthCapDiskL w.1 ∈ SphereS2 :=
  smoothSouthCapDiskL_mem_sphere (lt_of_le_of_lt (mem_closedBall_zero_iff.mp w.2) (by norm_num))

lemma contDiffAt_smoothSouthCapDiskL {w : Euc 2} (hw : ‖w‖ < 3) :
    ContDiffAt ℝ ∞ smoothSouthCapDiskL w :=
  reflectZEuc3CLE.contDiff.contDiffAt.comp w (contDiffAt_smoothNorthCapDiskL hw)

lemma smoothSouthCapDiskL_eq_doubleBeltMid {w : SphereS2}
    (hlo : -7 / 16 ≤ w.1 2) (hhi : w.1 2 < -5 / 16) :
    let r := neckR (2 * (w.1 2 + 1 / 2))
    let ρ := Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)
    smoothSouthCapDiskL (WithLp.toLp 2 ![r * (w.1 0 / ρ), r * (w.1 1 / ρ)]) = doubleBeltMid w.1 := by
  intro r ρ
  let wr := reflectZSphereS2 w
  have hwr_eq : neckR (2 * (wr.1 2 - 1 / 2)) = r := by
    dsimp only [wr, r, neckR, reflectZSphereS2, reflectZEuc3CLE]; simp; ring
  have hρ_eq : Real.sqrt (wr.1 0 ^ 2 + wr.1 1 ^ 2) = ρ := rfl
  have h := smoothNorthCapDiskL_eq_doubleBeltMid (w := wr) (by change 5 / 16 < -w.1 2; linarith)
    (by change -w.1 2 ≤ 7 / 16; linarith)
  have harg : (WithLp.toLp 2 ![neckR (2 * (wr.1 2 - 1 / 2)) * (wr.1 0 / Real.sqrt (wr.1 0 ^ 2 + wr.1 1 ^ 2)),
      neckR (2 * (wr.1 2 - 1 / 2)) * (wr.1 1 / Real.sqrt (wr.1 0 ^ 2 + wr.1 1 ^ 2))] : Euc 2) =
      WithLp.toLp 2 ![r * (w.1 0 / ρ), r * (w.1 1 / ρ)] := by
    rw [hwr_eq, hρ_eq]; rfl
  dsimp only at h
  rw [harg] at h
  unfold smoothSouthCapDiskL; rw [h]
  refine PiLp.ext fun i => match i with
    | 0 => by simp [reflectZEuc3CLE, doubleBeltMid, doubleBeltScale, wr, reflectZSphereS2]
    | 1 => by simp [reflectZEuc3CLE, doubleBeltMid, doubleBeltScale, wr, reflectZSphereS2]
    | 2 => by simp [reflectZEuc3CLE, doubleBeltMid, wr, reflectZSphereS2]

lemma reflectZ_smoothSouthCapDisk_eq_doubleCapSouth {w : SphereS2}
    (hlo : -11 / 16 < w.1 2) (hhi : w.1 2 ≤ -9 / 16) :
    let r := neckR (2 * (w.1 2 + 1 / 2))
    let ρ := Real.sqrt (w.1 0 ^ 2 + w.1 1 ^ 2)
    reflectZEuc3CLE (smoothSouthCapDisk (WithLp.toLp 2 ![r * (w.1 0 / ρ), r * (w.1 1 / ρ)])) =
      doubleCapSouth w.1 := by
  intro r ρ
  let wr := reflectZSphereS2 w
  have hwr_eq : neckR (2 * (wr.1 2 - 1 / 2)) = r := by
    dsimp only [wr, r, neckR, reflectZSphereS2, reflectZEuc3CLE]; simp; ring
  have hρ_eq : Real.sqrt (wr.1 0 ^ 2 + wr.1 1 ^ 2) = ρ := rfl
  have h := smoothSouthCapDisk_eq_doubleCapNorth (w := wr) (by change 9 / 16 ≤ -w.1 2; linarith)
    (by change -w.1 2 < 11 / 16; linarith)
  have harg : (WithLp.toLp 2 ![neckR (2 * (wr.1 2 - 1 / 2)) * (wr.1 0 / Real.sqrt (wr.1 0 ^ 2 + wr.1 1 ^ 2)),
      neckR (2 * (wr.1 2 - 1 / 2)) * (wr.1 1 / Real.sqrt (wr.1 0 ^ 2 + wr.1 1 ^ 2))] : Euc 2) =
      WithLp.toLp 2 ![r * (w.1 0 / ρ), r * (w.1 1 / ρ)] := by
    rw [hwr_eq, hρ_eq]; rfl
  dsimp only at h
  rw [harg] at h
  rw [h]; rfl

end Part2SmoothCaps

/-! ## Part 3 — `SmoothDoubleTubeNeckData`, Framing Construction & Bijectivity -/

section Part3SmoothDoubleTubeNeckData

/-- **Smooth-Across-Boundary Double-Tubed Annular Framed Neck Data (`SmoothDoubleTubeNeckData`)**:
Glues `L` (middle belt `|z| < 3/8`) to `gPos := G.shiftFrame v₁ r₀ hr₀ hb₁` (north cap `z > 5/8`)
and `gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D` (south cap `z < -5/8`, preserving 4D framing
orientation!) along two smooth ambient necks `ψ₁, ψ₂ : Euc4 → M` with smooth-across-`r = 1` cap
matching (`smoothSouthCapDisk`, `smoothNorthCapDiskL`, `smoothSouthCapDiskL`). -/
structure SmoothDoubleTubeNeckData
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
  agree_north_top : ∀ p : Euc 3 × Euc 2, p.1 ∈ SphereS2 → 9 / 16 < p.1 2 → p.1 2 < 41 / 64 →
    ‖p.2‖ < 3 / 2 →
    (G.shiftFrame v₁ r₀ hr₀ hb₁).extMap (doubleCapNorth p.1, p.2) = ψ₁ (neckModelMapZ (1 / 2) ε₁ p)
  agree_north_bot : ∀ p : Euc 3 × Euc 2, p.1 ∈ SphereS2 → 23 / 64 < p.1 2 → p.1 2 < 7 / 16 →
    ‖p.2‖ < 3 / 2 →
    L.extMap (doubleBeltMid p.1, p.2) = ψ₁ (neckModelMapZ (1 / 2) ε₁ p)
  agree_south_top : ∀ p : Euc 3 × Euc 2, p.1 ∈ SphereS2 → -7 / 16 < p.1 2 → p.1 2 < -23 / 64 →
    ‖p.2‖ < 3 / 2 →
    L.extMap (doubleBeltMid p.1, p.2) = ψ₂ (neckModelMapZ (-1 / 2) ε₂ p)
  agree_south_bot : ∀ p : Euc 3 × Euc 2, p.1 ∈ SphereS2 → -41 / 64 < p.1 2 → p.1 2 < -9 / 16 →
    ‖p.2‖ < 3 / 2 →
    (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.extMap (doubleCapSouth p.1, p.2) =
      ψ₂ (neckModelMapZ (-1 / 2) ε₂ p)
  cap_gPos : ∀ w : ClosedD2,
    ψ₁ (WithLp.toLp 2 ![w.1 0, w.1 1, 0, -1]) =
      (G.shiftFrame v₁ r₀ hr₀ hb₁).core ⟨smoothSouthCapDisk w.1, smoothSouthCapDisk_mem_sphere_closedD2 w⟩
  cap_L_north : ∀ w : ClosedD2,
    ψ₁ (WithLp.toLp 2 ![w.1 0, w.1 1, 0, 1]) =
      L.core ⟨smoothNorthCapDiskL w.1, smoothNorthCapDiskL_mem_sphere_closedD2 w⟩
  cap_L_south : ∀ w : ClosedD2,
    ψ₂ (WithLp.toLp 2 ![w.1 0, w.1 1, 0, -1]) =
      L.core ⟨smoothSouthCapDiskL w.1, smoothSouthCapDiskL_mem_sphere_closedD2 w⟩
  cap_gNeg : ∀ w : ClosedD2,
    ψ₂ (WithLp.toLp 2 ![w.1 0, w.1 1, 0, 1]) =
      (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core
        ⟨reflectZEuc3CLE (smoothSouthCapDisk w.1),
          (reflectZSphereS2 ⟨smoothSouthCapDisk w.1, smoothSouthCapDisk_mem_sphere_closedD2 w⟩).2⟩

/-- Smooth normal-fiber squash fixing `{‖v‖ ≤ 1 + 1/16}` identically and landing in `{‖v‖ < 3/2}`. -/
def doubleTubeSqV (v : Euc 2) : Euc 2 := radialBallSquash (1 + 1 / 16) (3 / 2) v

lemma contDiff_doubleTubeSqV : ContDiff ℝ ∞ doubleTubeSqV :=
  contDiff_radialBallSquash (by norm_num) (by norm_num)

lemma doubleTubeSqV_norm_lt (v : Euc 2) : ‖doubleTubeSqV v‖ < 3 / 2 :=
  mem_ball_zero_iff.mp (radialBallSquash_mem_ball (by norm_num) (by norm_num) v)

lemma doubleTubeSqV_eq_self {v : Euc 2} (hv : ‖v‖ ≤ 1 + 1 / 16) : doubleTubeSqV v = v :=
  radialBallSquash_eq_self (by norm_num) (by norm_num) (mem_closedBall_zero_iff.mpr hv)

/-- Explicit raw `extMap` underlying `SmoothDoubleTubeNeckData.toAnnularCInfFramedSphere`. -/
def SmoothDoubleTubeNeckData.extMapRaw
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂) (p : Euc 3 × Euc 2) : M :=
  let u := unitVec3 p.1
  let v := doubleTubeSqV p.2
  if 5 / 8 < u 2 then (G.shiftFrame v₁ r₀ hr₀ hb₁).extMap (doubleCapNorth u, v)
  else if 3 / 8 ≤ u 2 then N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (u, v))
  else if -3 / 8 < u 2 then L.extMap (doubleBeltMid u, v)
  else if -5 / 8 ≤ u 2 then N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (u, v))
  else (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.extMap (doubleCapSouth u, v)

lemma SmoothDoubleTubeNeckData.extMapRaw_eq_north_sq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0) (hz : 9 / 16 < (unitVec3 p.1) 2) :
    N.extMapRaw p = (G.shiftFrame v₁ r₀ hr₀ hb₁).extMap (doubleCapNorth (unitVec3 p.1), doubleTubeSqV p.2) := by
  unfold SmoothDoubleTubeNeckData.extMapRaw; dsimp only
  split_ifs with h1 h2 h3 h4
  · rfl
  · exact (N.agree_north_top (unitVec3 p.1, doubleTubeSqV p.2) (unitVec3_mem_sphere hp) hz (by linarith)
      (doubleTubeSqV_norm_lt p.2)).symm
  · linarith
  · linarith
  · linarith

lemma SmoothDoubleTubeNeckData.extMapRaw_eq_north
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0) (hz : 9 / 16 < (unitVec3 p.1) 2) (hv : ‖p.2‖ ≤ 1 + 1 / 16) :
    N.extMapRaw p = (G.shiftFrame v₁ r₀ hr₀ hb₁).extMap (doubleCapNorth (unitVec3 p.1), p.2) := by
  rw [N.extMapRaw_eq_north_sq hp hz, doubleTubeSqV_eq_self hv]

lemma SmoothDoubleTubeNeckData.extMapRaw_eq_neck1_sq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0)
    (hz1 : 23 / 64 < (unitVec3 p.1) 2) (hz2 : (unitVec3 p.1) 2 < 41 / 64) :
    N.extMapRaw p = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (unitVec3 p.1, doubleTubeSqV p.2)) := by
  unfold SmoothDoubleTubeNeckData.extMapRaw; dsimp only
  split_ifs with h1 h2 h3 h4
  · exact N.agree_north_top (unitVec3 p.1, doubleTubeSqV p.2) (unitVec3_mem_sphere hp) (by linarith) hz2
      (doubleTubeSqV_norm_lt p.2)
  · rfl
  · exact N.agree_north_bot (unitVec3 p.1, doubleTubeSqV p.2) (unitVec3_mem_sphere hp) hz1 (by linarith)
      (doubleTubeSqV_norm_lt p.2)
  · linarith
  · linarith

lemma SmoothDoubleTubeNeckData.extMapRaw_eq_neck1
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0)
    (hz1 : 23 / 64 < (unitVec3 p.1) 2) (hz2 : (unitVec3 p.1) 2 < 41 / 64) (hv : ‖p.2‖ ≤ 1 + 1 / 16) :
    N.extMapRaw p = N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (unitVec3 p.1, p.2)) := by
  rw [N.extMapRaw_eq_neck1_sq hp hz1 hz2, doubleTubeSqV_eq_self hv]

lemma SmoothDoubleTubeNeckData.extMapRaw_eq_mid_sq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0)
    (hz1 : -7 / 16 < (unitVec3 p.1) 2) (hz2 : (unitVec3 p.1) 2 < 7 / 16) :
    N.extMapRaw p = L.extMap (doubleBeltMid (unitVec3 p.1), doubleTubeSqV p.2) := by
  unfold SmoothDoubleTubeNeckData.extMapRaw; dsimp only
  split_ifs with h1 h2 h3 h4
  · linarith
  · exact (N.agree_north_bot (unitVec3 p.1, doubleTubeSqV p.2) (unitVec3_mem_sphere hp) (by linarith) hz2
      (doubleTubeSqV_norm_lt p.2)).symm
  · rfl
  · exact (N.agree_south_top (unitVec3 p.1, doubleTubeSqV p.2) (unitVec3_mem_sphere hp) hz1 (by linarith)
      (doubleTubeSqV_norm_lt p.2)).symm
  · linarith

lemma SmoothDoubleTubeNeckData.extMapRaw_eq_mid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0)
    (hz1 : -7 / 16 < (unitVec3 p.1) 2) (hz2 : (unitVec3 p.1) 2 < 7 / 16) (hv : ‖p.2‖ ≤ 1 + 1 / 16) :
    N.extMapRaw p = L.extMap (doubleBeltMid (unitVec3 p.1), p.2) := by
  rw [N.extMapRaw_eq_mid_sq hp hz1 hz2, doubleTubeSqV_eq_self hv]

lemma SmoothDoubleTubeNeckData.extMapRaw_eq_neck2_sq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0)
    (hz1 : -41 / 64 < (unitVec3 p.1) 2) (hz2 : (unitVec3 p.1) 2 < -23 / 64) :
    N.extMapRaw p = N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (unitVec3 p.1, doubleTubeSqV p.2)) := by
  unfold SmoothDoubleTubeNeckData.extMapRaw; dsimp only
  split_ifs with h1 h2 h3 h4
  · linarith
  · linarith
  · exact N.agree_south_top (unitVec3 p.1, doubleTubeSqV p.2) (unitVec3_mem_sphere hp) (by linarith) hz2
      (doubleTubeSqV_norm_lt p.2)
  · rfl
  · exact N.agree_south_bot (unitVec3 p.1, doubleTubeSqV p.2) (unitVec3_mem_sphere hp) hz1 (by linarith)
      (doubleTubeSqV_norm_lt p.2)

lemma SmoothDoubleTubeNeckData.extMapRaw_eq_neck2
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0)
    (hz1 : -41 / 64 < (unitVec3 p.1) 2) (hz2 : (unitVec3 p.1) 2 < -23 / 64) (hv : ‖p.2‖ ≤ 1 + 1 / 16) :
    N.extMapRaw p = N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (unitVec3 p.1, p.2)) := by
  rw [N.extMapRaw_eq_neck2_sq hp hz1 hz2, doubleTubeSqV_eq_self hv]

lemma SmoothDoubleTubeNeckData.extMapRaw_eq_south_sq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0) (hz : (unitVec3 p.1) 2 < -9 / 16) :
    N.extMapRaw p = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.extMap (doubleCapSouth (unitVec3 p.1), doubleTubeSqV p.2) := by
  unfold SmoothDoubleTubeNeckData.extMapRaw; dsimp only
  split_ifs with h1 h2 h3 h4
  · linarith
  · linarith
  · linarith
  · exact (N.agree_south_bot (unitVec3 p.1, doubleTubeSqV p.2) (unitVec3_mem_sphere hp) (by linarith) hz
      (doubleTubeSqV_norm_lt p.2)).symm
  · rfl

lemma SmoothDoubleTubeNeckData.extMapRaw_eq_south
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    {p : Euc 3 × Euc 2} (hp : p.1 ≠ 0) (hz : (unitVec3 p.1) 2 < -9 / 16) (hv : ‖p.2‖ ≤ 1 + 1 / 16) :
    N.extMapRaw p = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.extMap (doubleCapSouth (unitVec3 p.1), p.2) := by
  rw [N.extMapRaw_eq_south_sq hp hz, doubleTubeSqV_eq_self hv]

private lemma SmoothDoubleTubeNeckData.extMapRaw_contMDiffOn
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂) :
    ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ N.extMapRaw annularSphereDomain := by
  let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
  let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
  have hAnn_open : IsOpen annularSphereDomain := isOpen_annularSphereDomain
  have hz_cont_ann : ContinuousOn (fun p : Euc 3 × Euc 2 => (unitVec3 p.1) 2) annularSphereDomain :=
    fun p hp => ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp p
      ((contDiffAt_unitVec3 hp.1).comp p contDiffAt_fst)).continuousAt.continuousWithinAt
  intro p hp
  have hp_ne : p.1 ≠ 0 := hp.1
  set z := (unitVec3 p.1) 2
  by_cases hN : 9 / 16 < z
  · have hU_open : IsOpen (annularSphereDomain ∩ {q : Euc 3 × Euc 2 | 9 / 16 < (unitVec3 q.1) 2}) :=
      hz_cont_ann.isOpen_inter_preimage hAnn_open isOpen_Ioi
    have hEv : N.extMapRaw =ᶠ[𝓝 p] fun q => gPos.extMap (doubleCapNorth (unitVec3 q.1), doubleTubeSqV q.2) := by
      filter_upwards [hU_open.mem_nhds ⟨hp, hN⟩] with q hq
      exact N.extMapRaw_eq_north_sq hq.1.1 hq.2
    have h1 : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => doubleCapNorth (unitVec3 q.1)) p :=
      ContDiffAt.comp (g := doubleCapNorth) p (contDiffAt_doubleCapNorth hN)
        ((contDiffAt_unitVec3 hp_ne).comp p contDiffAt_fst)
    have hcomp_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => (doubleCapNorth (unitVec3 q.1), doubleTubeSqV q.2)) p :=
      h1.prodMk (contDiff_doubleTubeSqV.contDiffAt.comp p contDiffAt_snd)
    have hne_cap : doubleCapNorth (unitVec3 p.1) ≠ 0 := fun h0 => by
      have hm := doubleCapNorth_mem_sphere (w := ⟨unitVec3 p.1, unitVec3_mem_sphere hp_ne⟩) hN
      have hn := mem_sphere_zero_iff_norm.mp hm; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hg_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ gPos.extMap (doubleCapNorth (unitVec3 p.1), doubleTubeSqV p.2) :=
      gPos.contMDiffOn_extMap.contMDiffAt (hAnn_open.mem_nhds ⟨hne_cap, trivial⟩)
    exact ((hg_at.comp p hcomp_cd.contMDiffAt).congr_of_eventuallyEq hEv).contMDiffWithinAt
  · push Not at hN
    by_cases hK1 : 23 / 64 < z
    · have hU_open : IsOpen (annularSphereDomain ∩ {q : Euc 3 × Euc 2 | (unitVec3 q.1) 2 ∈ Ioo (23 / 64 : ℝ) (41 / 64)}) :=
        hz_cont_ann.isOpen_inter_preimage hAnn_open isOpen_Ioo
      have hEv : N.extMapRaw =ᶠ[𝓝 p] fun q => N.ψ₁ (neckModelMapZ (1 / 2) N.ε₁ (unitVec3 q.1, doubleTubeSqV q.2)) := by
        filter_upwards [hU_open.mem_nhds ⟨hp, hK1, by linarith⟩] with q hq
        exact N.extMapRaw_eq_neck1_sq hq.1.1 hq.2.1 hq.2.2
      have hρ_pos : 0 < unitVec3 p.1 0 ^ 2 + unitVec3 p.1 1 ^ 2 := by
        rw [unitVec3_sq_xy hp_ne]; nlinarith
      have hcomp_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => neckModelMapZ (1 / 2) N.ε₁ (unitVec3 q.1, doubleTubeSqV q.2)) p :=
        (contDiffAt_neckModelMapZ (1 / 2) N.ε₁ hρ_pos).comp p
          (((contDiffAt_unitVec3 hp_ne).comp p contDiffAt_fst).prodMk (contDiff_doubleTubeSqV.contDiffAt.comp p contDiffAt_snd))
      exact ((N.contMDiff_ψ₁.contMDiffAt.comp p hcomp_cd.contMDiffAt).congr_of_eventuallyEq hEv).contMDiffWithinAt
    · push Not at hK1
      by_cases hM : -3 / 8 < z
      · have hU_open : IsOpen (annularSphereDomain ∩ {q : Euc 3 × Euc 2 | (unitVec3 q.1) 2 ∈ Ioo (-7 / 16 : ℝ) (7 / 16)}) :=
          hz_cont_ann.isOpen_inter_preimage hAnn_open isOpen_Ioo
        have hEv : N.extMapRaw =ᶠ[𝓝 p] fun q => L.extMap (doubleBeltMid (unitVec3 q.1), doubleTubeSqV q.2) := by
          filter_upwards [hU_open.mem_nhds ⟨hp, by linarith, by linarith⟩] with q hq
          exact N.extMapRaw_eq_mid_sq hq.1.1 hq.2.1 hq.2.2
        have habs : |z| < 7 / 16 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have h1 : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => doubleBeltMid (unitVec3 q.1)) p :=
          ContDiffAt.comp (g := doubleBeltMid) p (contDiffAt_doubleBeltMid habs)
            ((contDiffAt_unitVec3 hp_ne).comp p contDiffAt_fst)
        have hcomp_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => (doubleBeltMid (unitVec3 q.1), doubleTubeSqV q.2)) p :=
          h1.prodMk (contDiff_doubleTubeSqV.contDiffAt.comp p contDiffAt_snd)
        have hne_mid : doubleBeltMid (unitVec3 p.1) ≠ 0 := fun h0 => by
          have hm := doubleBeltMid_mem_sphere (w := ⟨unitVec3 p.1, unitVec3_mem_sphere hp_ne⟩) habs
          have hn := mem_sphere_zero_iff_norm.mp hm; rw [h0, norm_zero] at hn; exact zero_ne_one hn
        have hL_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ L.extMap (doubleBeltMid (unitVec3 p.1), doubleTubeSqV p.2) :=
          L.contMDiffOn_extMap.contMDiffAt (hAnn_open.mem_nhds ⟨hne_mid, trivial⟩)
        exact ((hL_at.comp p hcomp_cd.contMDiffAt).congr_of_eventuallyEq hEv).contMDiffWithinAt
      · push Not at hM
        by_cases hK2 : -5 / 8 < z
        · have hU_open : IsOpen (annularSphereDomain ∩ {q : Euc 3 × Euc 2 | (unitVec3 q.1) 2 ∈ Ioo (-41 / 64 : ℝ) (-23 / 64)}) :=
            hz_cont_ann.isOpen_inter_preimage hAnn_open isOpen_Ioo
          have hEv : N.extMapRaw =ᶠ[𝓝 p] fun q => N.ψ₂ (neckModelMapZ (-1 / 2) N.ε₂ (unitVec3 q.1, doubleTubeSqV q.2)) := by
            filter_upwards [hU_open.mem_nhds ⟨hp, by linarith, by linarith⟩] with q hq
            exact N.extMapRaw_eq_neck2_sq hq.1.1 hq.2.1 hq.2.2
          have hρ_pos : 0 < unitVec3 p.1 0 ^ 2 + unitVec3 p.1 1 ^ 2 := by
            rw [unitVec3_sq_xy hp_ne]; nlinarith
          have hcomp_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => neckModelMapZ (-1 / 2) N.ε₂ (unitVec3 q.1, doubleTubeSqV q.2)) p :=
            (contDiffAt_neckModelMapZ (-1 / 2) N.ε₂ hρ_pos).comp p
              (((contDiffAt_unitVec3 hp_ne).comp p contDiffAt_fst).prodMk (contDiff_doubleTubeSqV.contDiffAt.comp p contDiffAt_snd))
          exact ((N.contMDiff_ψ₂.contMDiffAt.comp p hcomp_cd.contMDiffAt).congr_of_eventuallyEq hEv).contMDiffWithinAt
        · push Not at hK2
          have hS_lt : z < -9 / 16 := by linarith
          have hU_open : IsOpen (annularSphereDomain ∩ {q : Euc 3 × Euc 2 | (unitVec3 q.1) 2 < -9 / 16}) :=
            hz_cont_ann.isOpen_inter_preimage hAnn_open isOpen_Iio
          have hEv : N.extMapRaw =ᶠ[𝓝 p] fun q => gNeg.extMap (doubleCapSouth (unitVec3 q.1), doubleTubeSqV q.2) := by
            filter_upwards [hU_open.mem_nhds ⟨hp, hS_lt⟩] with q hq
            exact N.extMapRaw_eq_south_sq hq.1.1 hq.2
          have h1 : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => doubleCapSouth (unitVec3 q.1)) p :=
            ContDiffAt.comp (g := doubleCapSouth) p (contDiffAt_doubleCapSouth hS_lt)
              ((contDiffAt_unitVec3 hp_ne).comp p contDiffAt_fst)
          have hcomp_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => (doubleCapSouth (unitVec3 q.1), doubleTubeSqV q.2)) p :=
            h1.prodMk (contDiff_doubleTubeSqV.contDiffAt.comp p contDiffAt_snd)
          have hne_cap : doubleCapSouth (unitVec3 p.1) ≠ 0 := fun h0 => by
            have hm := doubleCapSouth_mem_sphere (w := ⟨unitVec3 p.1, unitVec3_mem_sphere hp_ne⟩) hS_lt
            have hn := mem_sphere_zero_iff_norm.mp hm; rw [h0, norm_zero] at hn; exact zero_ne_one hn
          have hg_at : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ gNeg.extMap (doubleCapSouth (unitVec3 p.1), doubleTubeSqV p.2) :=
            gNeg.contMDiffOn_extMap.contMDiffAt (hAnn_open.mem_nhds ⟨hne_cap, trivial⟩)
          exact ((hg_at.comp p hcomp_cd.contMDiffAt).congr_of_eventuallyEq hEv).contMDiffWithinAt

private lemma SmoothDoubleTubeNeckData.extMapRaw_locally_injective
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (p : SphereS2 × ClosedD2) :
    ∃ U ∈ 𝓝 p, Set.InjOn (fun q : SphereS2 × ClosedD2 => N.extMapRaw (q.1.1, q.2.1)) U := by
  let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
  let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
  have hz_c : Continuous (fun q : SphereS2 × ClosedD2 => q.1.1 2) :=
    (PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_fst)
  have hne_s : ∀ w : SphereS2, w.1 ≠ 0 := fun w h0 => by
    have hn := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hv_le : ∀ v : ClosedD2, ‖v.1‖ ≤ 1 + 1 / 16 := fun v =>
    (mem_closedBall_zero_iff.mp v.2).trans (by norm_num)
  by_cases hN : 5 / 8 < p.1.1 2
  · have hpN : (9 / 16 : ℝ) < p.1.1 2 := by linarith
    let w' : SphereS2 := ⟨doubleCapNorth p.1.1, doubleCapNorth_mem_sphere hpN⟩
    obtain ⟨U₀, hU₀, hU₀_inj⟩ := gPos.locally_injective (w', p.2)
    let Φ : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
      if h : 9 / 16 < q.1.1 2 then (⟨doubleCapNorth q.1.1, doubleCapNorth_mem_sphere h⟩, q.2) else q
    have hΦ_tendsto : Tendsto Φ (𝓝 p) (𝓝 (w', p.2)) := by
      rw [show 𝓝 (w', p.2) = 𝓝 w' ×ˢ 𝓝 p.2 from nhds_prod_eq]
      change Tendsto (fun q => ((Φ q).1, (Φ q).2)) (𝓝 p) (𝓝 w' ×ˢ 𝓝 p.2)
      refine Filter.Tendsto.prodMk ?_ ?_
      · rw [tendsto_subtype_rng]
        have h1 : Tendsto (fun q : SphereS2 × ClosedD2 => doubleCapNorth q.1.1) (𝓝 p) (𝓝 (doubleCapNorth p.1.1)) :=
          (contDiffAt_doubleCapNorth hpN).continuousAt.tendsto.comp
            (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto
        exact h1.congr' (by
          filter_upwards [(isOpen_Ioi.preimage hz_c).mem_nhds hpN] with q hq
          have hq' : 9 / 16 < q.1.1 2 := hq
          dsimp only [Function.comp_apply, Φ]; rw [dite_eq_left hq'])
      · have h2 : (fun q : SphereS2 × ClosedD2 => (Φ q).2) = Prod.snd := by
          funext q; dsimp only [Φ]; split_ifs <;> rfl
        rw [h2]; exact continuous_snd.continuousAt.tendsto
    let V : Set (SphereS2 × ClosedD2) := {q | 9 / 16 < q.1.1 2} ∩ Φ ⁻¹' U₀
    refine ⟨V, Filter.inter_mem ((isOpen_Ioi.preimage hz_c).mem_nhds hpN) (hΦ_tendsto hU₀), fun a ha b hb hEq => ?_⟩
    have haN : 9 / 16 < a.1.1 2 := ha.1; have hbN : 9 / 16 < b.1.1 2 := hb.1
    have hfa : N.extMapRaw (a.1.1, a.2.1) = gPos.framing (Φ a) := by
      have hua : unitVec3 a.1.1 = a.1.1 := unitVec3_of_mem_sphere a.1.2
      have haz : 9 / 16 < (unitVec3 a.1.1) 2 := by rw [hua]; exact haN
      have h1 := N.extMapRaw_eq_north (p := (a.1.1, a.2.1)) (hne_s a.1) haz (hv_le a.2)
      rw [hua] at h1; rw [h1]; simp only [Φ, dite_eq_left haN]
      exact gPos.extMap_eq ⟨doubleCapNorth a.1.1, doubleCapNorth_mem_sphere haN⟩ a.2
    have hfb : N.extMapRaw (b.1.1, b.2.1) = gPos.framing (Φ b) := by
      have hub : unitVec3 b.1.1 = b.1.1 := unitVec3_of_mem_sphere b.1.2
      have hbz : 9 / 16 < (unitVec3 b.1.1) 2 := by rw [hub]; exact hbN
      have h1 := N.extMapRaw_eq_north (p := (b.1.1, b.2.1)) (hne_s b.1) hbz (hv_le b.2)
      rw [hub] at h1; rw [h1]; simp only [Φ, dite_eq_left hbN]
      exact gPos.extMap_eq ⟨doubleCapNorth b.1.1, doubleCapNorth_mem_sphere hbN⟩ b.2
    have hΦeq : Φ a = Φ b := hU₀_inj ha.2 hb.2 (hfa.symm.trans (hEq.trans hfb))
    simp only [Φ, dite_eq_left haN, dite_eq_left hbN] at hΦeq
    have hvec : doubleCapNorth a.1.1 = doubleCapNorth b.1.1 := congrArg (fun x => x.1.1) hΦeq
    have hz_eq : a.1.1 2 = b.1.1 2 :=
      strictMono_doubleCapLatNorth.injective (congrArg (fun x : Euc 3 => x 2) hvec)
    have hsc_ne : doubleCapScaleNorth (a.1.1 2) ≠ 0 := (doubleCapScaleNorth_pos haN).ne'
    have h0 : a.1.1 0 = b.1.1 0 := mul_left_cancel₀ hsc_ne (by
      have h := congrArg (fun x : Euc 3 => x 0) hvec
      simp only [doubleCapNorth, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
      rw [hz_eq] at h ⊢; exact h)
    have h1 : a.1.1 1 = b.1.1 1 := mul_left_cancel₀ hsc_ne (by
      have h := congrArg (fun x : Euc 3 => x 1) hvec
      simp only [doubleCapNorth, WithLp.ofLp_toLp, Matrix.cons_val_one] at h
      rw [hz_eq] at h ⊢; exact h)
    have hsnd : a.2 = b.2 := (Prod.mk.inj hΦeq).2
    exact Prod.ext (Subtype.ext (PiLp.ext fun i => match i with | 0 => h0 | 1 => h1 | 2 => hz_eq)) hsnd
  · push Not at hN
    by_cases hK1 : 3 / 8 ≤ p.1.1 2
    · obtain ⟨U₀, hU₀, hU₀_inj⟩ := N.neck₁_loc_inj p (abs_le.mpr ⟨by linarith, by linarith⟩)
      let V := U₀ ∩ {q : SphereS2 × ClosedD2 | q.1.1 2 ∈ Ioo (23 / 64 : ℝ) (41 / 64)}
      refine ⟨V, Filter.inter_mem hU₀ ((isOpen_Ioo.preimage hz_c).mem_nhds ⟨by linarith, by linarith⟩),
        fun a ha b hb hEq => hU₀_inj ha.1 hb.1 ?_⟩
      have hua : unitVec3 a.1.1 = a.1.1 := unitVec3_of_mem_sphere a.1.2
      have hub : unitVec3 b.1.1 = b.1.1 := unitVec3_of_mem_sphere b.1.2
      have ha1 : 23 / 64 < (unitVec3 a.1.1) 2 := by rw [hua]; exact ha.2.1
      have ha2 : (unitVec3 a.1.1) 2 < 41 / 64 := by rw [hua]; exact ha.2.2
      have hb1 : 23 / 64 < (unitVec3 b.1.1) 2 := by rw [hub]; exact hb.2.1
      have hb2 : (unitVec3 b.1.1) 2 < 41 / 64 := by rw [hub]; exact hb.2.2
      have hfa := N.extMapRaw_eq_neck1 (p := (a.1.1, a.2.1)) (hne_s a.1) ha1 ha2 (hv_le a.2)
      have hfb := N.extMapRaw_eq_neck1 (p := (b.1.1, b.2.1)) (hne_s b.1) hb1 hb2 (hv_le b.2)
      rw [hua] at hfa; rw [hub] at hfb
      exact hfa.symm.trans (hEq.trans hfb)
    · push Not at hK1
      by_cases hM : -3 / 8 < p.1.1 2
      · have habs : |p.1.1 2| < 7 / 16 := abs_lt.mpr ⟨by linarith, by linarith⟩
        let w' : SphereS2 := ⟨doubleBeltMid p.1.1, doubleBeltMid_mem_sphere habs⟩
        obtain ⟨U₀, hU₀, hU₀_inj⟩ := L.locally_injective (w', p.2)
        let Φ : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
          if h : |q.1.1 2| < 7 / 16 then (⟨doubleBeltMid q.1.1, doubleBeltMid_mem_sphere h⟩, q.2) else q
        have hΦ_tendsto : Tendsto Φ (𝓝 p) (𝓝 (w', p.2)) := by
          rw [show 𝓝 (w', p.2) = 𝓝 w' ×ˢ 𝓝 p.2 from nhds_prod_eq]
          change Tendsto (fun q => ((Φ q).1, (Φ q).2)) (𝓝 p) (𝓝 w' ×ˢ 𝓝 p.2)
          refine Filter.Tendsto.prodMk ?_ ?_
          · rw [tendsto_subtype_rng]
            have h1 : Tendsto (fun q : SphereS2 × ClosedD2 => doubleBeltMid q.1.1) (𝓝 p) (𝓝 (doubleBeltMid p.1.1)) :=
              (contDiffAt_doubleBeltMid habs).continuousAt.tendsto.comp
                (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto
            exact h1.congr' (by
              filter_upwards [(isOpen_Iio.preimage (continuous_abs.comp hz_c)).mem_nhds habs] with q hq
              have hq' : |q.1.1 2| < 7 / 16 := hq
              dsimp only [Function.comp_apply, Φ]; rw [dite_eq_left hq'])
          · have h2 : (fun q : SphereS2 × ClosedD2 => (Φ q).2) = Prod.snd := by
              funext q; dsimp only [Φ]; split_ifs <;> rfl
            rw [h2]; exact continuous_snd.continuousAt.tendsto
        let V : Set (SphereS2 × ClosedD2) := {q | |q.1.1 2| < 7 / 16} ∩ Φ ⁻¹' U₀
        refine ⟨V, Filter.inter_mem ((isOpen_Iio.preimage (continuous_abs.comp hz_c)).mem_nhds habs)
          (hΦ_tendsto hU₀), fun a ha b hb hEq => ?_⟩
        have haM : |a.1.1 2| < 7 / 16 := ha.1; have hbM : |b.1.1 2| < 7 / 16 := hb.1
        have hfa : N.extMapRaw (a.1.1, a.2.1) = L.framing (Φ a) := by
          have hua : unitVec3 a.1.1 = a.1.1 := unitVec3_of_mem_sphere a.1.2
          have ha1 : -7 / 16 < (unitVec3 a.1.1) 2 := by rw [hua]; linarith [(abs_lt.mp haM).1]
          have ha2 : (unitVec3 a.1.1) 2 < 7 / 16 := by rw [hua]; exact (abs_lt.mp haM).2
          have h1 := N.extMapRaw_eq_mid (p := (a.1.1, a.2.1)) (hne_s a.1) ha1 ha2 (hv_le a.2)
          rw [hua] at h1; rw [h1]; simp only [Φ, dite_eq_left haM]
          exact L.extMap_eq ⟨doubleBeltMid a.1.1, doubleBeltMid_mem_sphere haM⟩ a.2
        have hfb : N.extMapRaw (b.1.1, b.2.1) = L.framing (Φ b) := by
          have hub : unitVec3 b.1.1 = b.1.1 := unitVec3_of_mem_sphere b.1.2
          have hb1 : -7 / 16 < (unitVec3 b.1.1) 2 := by rw [hub]; linarith [(abs_lt.mp hbM).1]
          have hb2 : (unitVec3 b.1.1) 2 < 7 / 16 := by rw [hub]; exact (abs_lt.mp hbM).2
          have h1 := N.extMapRaw_eq_mid (p := (b.1.1, b.2.1)) (hne_s b.1) hb1 hb2 (hv_le b.2)
          rw [hub] at h1; rw [h1]; simp only [Φ, dite_eq_left hbM]
          exact L.extMap_eq ⟨doubleBeltMid b.1.1, doubleBeltMid_mem_sphere hbM⟩ b.2
        have hΦeq : Φ a = Φ b := hU₀_inj ha.2 hb.2 (hfa.symm.trans (hEq.trans hfb))
        simp only [Φ, dite_eq_left haM, dite_eq_left hbM] at hΦeq
        have hvec : doubleBeltMid a.1.1 = doubleBeltMid b.1.1 := congrArg (fun x => x.1.1) hΦeq
        have hz_eq : a.1.1 2 = b.1.1 2 := by
          have h := congrArg (fun x : Euc 3 => x 2) hvec
          simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
          linarith
        have hsc_ne : doubleBeltScale (a.1.1 2) ≠ 0 := (doubleBeltScale_pos haM).ne'
        have h0 : a.1.1 0 = b.1.1 0 := mul_left_cancel₀ hsc_ne (by
          have h := congrArg (fun x : Euc 3 => x 0) hvec
          simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h
          rw [hz_eq] at h ⊢; exact h)
        have h1 : a.1.1 1 = b.1.1 1 := mul_left_cancel₀ hsc_ne (by
          have h := congrArg (fun x : Euc 3 => x 1) hvec
          simp only [doubleBeltMid, WithLp.ofLp_toLp, Matrix.cons_val_one] at h
          rw [hz_eq] at h ⊢; exact h)
        have hsnd : a.2 = b.2 := (Prod.mk.inj hΦeq).2
        exact Prod.ext (Subtype.ext (PiLp.ext fun i => match i with | 0 => h0 | 1 => h1 | 2 => hz_eq)) hsnd
      · push Not at hM
        by_cases hK2 : -5 / 8 ≤ p.1.1 2
        · obtain ⟨U₀, hU₀, hU₀_inj⟩ := N.neck₂_loc_inj p (abs_le.mpr ⟨by linarith, by linarith⟩)
          let V := U₀ ∩ {q : SphereS2 × ClosedD2 | q.1.1 2 ∈ Ioo (-41 / 64 : ℝ) (-23 / 64)}
          refine ⟨V, Filter.inter_mem hU₀ ((isOpen_Ioo.preimage hz_c).mem_nhds ⟨by linarith, by linarith⟩),
            fun a ha b hb hEq => hU₀_inj ha.1 hb.1 ?_⟩
          have hua : unitVec3 a.1.1 = a.1.1 := unitVec3_of_mem_sphere a.1.2
          have hub : unitVec3 b.1.1 = b.1.1 := unitVec3_of_mem_sphere b.1.2
          have ha1 : -41 / 64 < (unitVec3 a.1.1) 2 := by rw [hua]; exact ha.2.1
          have ha2 : (unitVec3 a.1.1) 2 < -23 / 64 := by rw [hua]; exact ha.2.2
          have hb1 : -41 / 64 < (unitVec3 b.1.1) 2 := by rw [hub]; exact hb.2.1
          have hb2 : (unitVec3 b.1.1) 2 < -23 / 64 := by rw [hub]; exact hb.2.2
          have hfa := N.extMapRaw_eq_neck2 (p := (a.1.1, a.2.1)) (hne_s a.1) ha1 ha2 (hv_le a.2)
          have hfb := N.extMapRaw_eq_neck2 (p := (b.1.1, b.2.1)) (hne_s b.1) hb1 hb2 (hv_le b.2)
          rw [hua] at hfa; rw [hub] at hfb
          exact hfa.symm.trans (hEq.trans hfb)
        · push Not at hK2
          have hpS : p.1.1 2 < (-9 / 16 : ℝ) := by linarith
          let w' : SphereS2 := ⟨doubleCapSouth p.1.1, doubleCapSouth_mem_sphere hpS⟩
          obtain ⟨U₀, hU₀, hU₀_inj⟩ := gNeg.locally_injective (w', p.2)
          let Φ : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
            if h : q.1.1 2 < -9 / 16 then (⟨doubleCapSouth q.1.1, doubleCapSouth_mem_sphere h⟩, q.2) else q
          have hΦ_tendsto : Tendsto Φ (𝓝 p) (𝓝 (w', p.2)) := by
            rw [show 𝓝 (w', p.2) = 𝓝 w' ×ˢ 𝓝 p.2 from nhds_prod_eq]
            change Tendsto (fun q => ((Φ q).1, (Φ q).2)) (𝓝 p) (𝓝 w' ×ˢ 𝓝 p.2)
            refine Filter.Tendsto.prodMk ?_ ?_
            · rw [tendsto_subtype_rng]
              have h1 : Tendsto (fun q : SphereS2 × ClosedD2 => doubleCapSouth q.1.1) (𝓝 p) (𝓝 (doubleCapSouth p.1.1)) :=
                (contDiffAt_doubleCapSouth hpS).continuousAt.tendsto.comp
                  (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto
              exact h1.congr' (by
                filter_upwards [(isOpen_Iio.preimage hz_c).mem_nhds hpS] with q hq
                have hq' : q.1.1 2 < -9 / 16 := hq
                dsimp only [Function.comp_apply, Φ]; rw [dite_eq_left hq'])
            · have h2 : (fun q : SphereS2 × ClosedD2 => (Φ q).2) = Prod.snd := by
                funext q; dsimp only [Φ]; split_ifs <;> rfl
              rw [h2]; exact continuous_snd.continuousAt.tendsto
          let V : Set (SphereS2 × ClosedD2) := {q | q.1.1 2 < -9 / 16} ∩ Φ ⁻¹' U₀
          refine ⟨V, Filter.inter_mem ((isOpen_Iio.preimage hz_c).mem_nhds hpS) (hΦ_tendsto hU₀), fun a ha b hb hEq => ?_⟩
          have haS : a.1.1 2 < -9 / 16 := ha.1; have hbS : b.1.1 2 < -9 / 16 := hb.1
          have hfa : N.extMapRaw (a.1.1, a.2.1) = gNeg.framing (Φ a) := by
            have hua : unitVec3 a.1.1 = a.1.1 := unitVec3_of_mem_sphere a.1.2
            have haz : (unitVec3 a.1.1) 2 < -9 / 16 := by rw [hua]; exact haS
            have h1 := N.extMapRaw_eq_south (p := (a.1.1, a.2.1)) (hne_s a.1) haz (hv_le a.2)
            rw [hua] at h1; rw [h1]; simp only [Φ, dite_eq_left haS]
            exact gNeg.extMap_eq ⟨doubleCapSouth a.1.1, doubleCapSouth_mem_sphere haS⟩ a.2
          have hfb : N.extMapRaw (b.1.1, b.2.1) = gNeg.framing (Φ b) := by
            have hub : unitVec3 b.1.1 = b.1.1 := unitVec3_of_mem_sphere b.1.2
            have hbz : (unitVec3 b.1.1) 2 < -9 / 16 := by rw [hub]; exact hbS
            have h1 := N.extMapRaw_eq_south (p := (b.1.1, b.2.1)) (hne_s b.1) hbz (hv_le b.2)
            rw [hub] at h1; rw [h1]; simp only [Φ, dite_eq_left hbS]
            exact gNeg.extMap_eq ⟨doubleCapSouth b.1.1, doubleCapSouth_mem_sphere hbS⟩ b.2
          have hΦeq : Φ a = Φ b := hU₀_inj ha.2 hb.2 (hfa.symm.trans (hEq.trans hfb))
          simp only [Φ, dite_eq_left haS, dite_eq_left hbS] at hΦeq
          have hvec : doubleCapNorth (reflectZSphereS2 a.1).1 = doubleCapNorth (reflectZSphereS2 b.1).1 :=
            reflectZEuc3CLE.injective (congrArg (fun x => x.1.1) hΦeq)
          have hz_eq : (reflectZSphereS2 a.1).1 2 = (reflectZSphereS2 b.1).1 2 :=
            strictMono_doubleCapLatNorth.injective (congrArg (fun x : Euc 3 => x 2) hvec)
          have h2 : a.1.1 2 = b.1.1 2 := by
            change -a.1.1 2 = -b.1.1 2 at hz_eq; linarith
          have hsc_ne : doubleCapScaleNorth (-a.1.1 2) ≠ 0 :=
            (doubleCapScaleNorth_pos (by linarith : (9 / 16 : ℝ) < -a.1.1 2)).ne'
          have h0 : a.1.1 0 = b.1.1 0 := mul_left_cancel₀ hsc_ne (by
            have h := congrArg (fun x : Euc 3 => x 0) hvec
            change doubleCapScaleNorth (-a.1.1 2) * a.1.1 0 = doubleCapScaleNorth (-b.1.1 2) * b.1.1 0 at h
            rw [← h2] at h; exact h)
          have h1 : a.1.1 1 = b.1.1 1 := mul_left_cancel₀ hsc_ne (by
            have h := congrArg (fun x : Euc 3 => x 1) hvec
            change doubleCapScaleNorth (-a.1.1 2) * a.1.1 1 = doubleCapScaleNorth (-b.1.1 2) * b.1.1 1 at h
            rw [← h2] at h; exact h)
          have hsnd : a.2 = b.2 := (Prod.mk.inj hΦeq).2
          exact Prod.ext (Subtype.ext (PiLp.ext fun i => match i with | 0 => h0 | 1 => h1 | 2 => h2)) hsnd

/-- Builds the genuine `AnnularCInfFramedSphere M K` from `SmoothDoubleTubeNeckData`! -/
def SmoothDoubleTubeNeckData.toAnnularCInfFramedSphere
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂) :
    AnnularCInfFramedSphere M K :=
  let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
  let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
  have hExt_md := N.extMapRaw_contMDiffOn
  have hfr_cont : Continuous (fun p : SphereS2 × ClosedD2 => N.extMapRaw (p.1.1, p.2.1)) :=
    hExt_md.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨fun h0 => by
        change p.1.1 = 0 at h0
        have hn := mem_sphere_zero_iff_norm.mp p.1.2; rw [h0, norm_zero] at hn; exact zero_ne_one hn, trivial⟩
  have hdisj : Disjoint (Set.range (fun p : SphereS2 × ClosedD2 => N.extMapRaw (p.1.1, p.2.1))) K := by
    rw [Set.disjoint_left]
    rintro m ⟨p, rfl⟩ hK
    have hu : unitVec3 p.1.1 = p.1.1 := unitVec3_of_mem_sphere p.1.2
    have hv : doubleTubeSqV p.2.1 = p.2.1 := doubleTubeSqV_eq_self ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
    unfold SmoothDoubleTubeNeckData.extMapRaw at hK; dsimp only at hK; rw [hu, hv] at hK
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
  { framing := ⟨fun p => N.extMapRaw (p.1.1, p.2.1), hfr_cont⟩
    disjoint_K := hdisj
    locally_injective := N.extMapRaw_locally_injective
    extMap := N.extMapRaw
    contMDiffOn_extMap := hExt_md
    extMap_eq := fun _ _ => rfl }

/-- Exact range inclusion of `SmoothDoubleTubeNeckData.toAnnularCInfFramedSphere.framing`. -/
theorem SmoothDoubleTubeNeckData.range_framing_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂) :
    Set.range N.toAnnularCInfFramedSphere.framing ⊆
      Set.range L.framing ∪ Set.range G.framing ∪
      (N.ψ₁ '' (neckModelMapZ (1 / 2) N.ε₁ '' {p : Euc 3 × Euc 2 | p.1 ∈ SphereS2 ∧ |p.1 2 - 1 / 2| ≤ 1 / 8 ∧ p.2 ∈ Metric.closedBall 0 1})) ∪
      (N.ψ₂ '' (neckModelMapZ (-1 / 2) N.ε₂ '' {p : Euc 3 × Euc 2 | p.1 ∈ SphereS2 ∧ |p.1 2 + 1 / 2| ≤ 1 / 8 ∧ p.2 ∈ Metric.closedBall 0 1})) := by
  rintro _ ⟨⟨w, v⟩, rfl⟩
  change N.extMapRaw (w.1, v.1) ∈ _
  unfold SmoothDoubleTubeNeckData.extMapRaw; dsimp only
  rw [unitVec3_of_mem_sphere w.2, doubleTubeSqV_eq_self (le_trans (mem_closedBall_zero_iff.mp v.2) (by norm_num))]
  split_ifs with h1 h2 h3 h4
  · left; left; right
    let w' : SphereS2 := ⟨doubleCapNorth w.1, doubleCapNorth_mem_sphere (by linarith)⟩
    rw [(G.shiftFrame v₁ r₀ hr₀ hb₁).extMap_eq w' v]
    exact G.shiftFrame_range_subset v₁ r₀ hr₀ hb₁ ⟨(w', v), rfl⟩
  · left; right
    exact ⟨neckModelMapZ (1 / 2) N.ε₁ (w.1, v.1),
      ⟨(w.1, v.1), ⟨w.2, abs_le.mpr ⟨by linarith, by linarith⟩, v.2⟩, rfl⟩, rfl⟩
  · left; left; left
    let w' : SphereS2 := ⟨doubleBeltMid w.1, doubleBeltMid_mem_sphere (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
    rw [L.extMap_eq w' v]; exact ⟨(w', v), rfl⟩
  · right
    exact ⟨neckModelMapZ (-1 / 2) N.ε₂ (w.1, v.1),
      ⟨(w.1, v.1), ⟨w.2, abs_le.mpr ⟨by linarith, by linarith⟩, v.2⟩, rfl⟩, rfl⟩
  · left; left; right
    let w' : SphereS2 := ⟨doubleCapSouth w.1, doubleCapSouth_mem_sphere (by linarith)⟩
    rw [((G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D).extMap_eq w' v]
    have hmem : (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.framing (w', v) ∈
        Set.range (G.shiftFrame v₂ r₀ hr₀ hb₂).framing := by
      rw [← (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D_range_framing]; exact ⟨(w', v), rfl⟩
    exact G.shiftFrame_range_subset v₂ r₀ hr₀ hb₂ hmem

end Part3SmoothDoubleTubeNeckData

end Poincare4DModern.Outer
