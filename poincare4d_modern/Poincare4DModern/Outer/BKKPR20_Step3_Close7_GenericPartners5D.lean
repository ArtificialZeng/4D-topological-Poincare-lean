import Poincare4DModern.Outer.BKKPR20_Step3_Close7_GenericSpherePert5D
import Poincare4DModern.Outer.BKKPR20_Step3_PartnerDualClearance5D
import Poincare4DModern.Outer.BKKPR20_Step3_AlignedPartnerPoleHits5D
import Poincare4DModern.Outer.BKKPR20_Step3_IntrinsicFrameSign5D
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapCoordinates5D
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D
import Poincare4DModern.Outer.BKKPR20_Step3_A7_CollarSystem5D
import Poincare4DModern.Outer.BKKPR20_Step3_PartnerIntersectionTransport5D

/-!
# Close7 Module 2: Oriented, Fiber-Separated, Generic Transversal Partner Family

Builds on Close7 Module 1 (`BKKPR20_Step3_Close7_GenericSpherePert5D`) and the gated A7/S3
primitives to construct the full generic transversal partner family `Step3GenericPartnerFamily5D`
needed for double-tubed Clifford dual neck assembly:

1. **Section 1**: Elementary transverse-sign, Möbius south-pole zone, intrinsic frame-sign
   invariance (`shiftFrame`, `reparamS2`, `reverseOrientZ4D`, local agreement), and
   algebraic-intersection transport under `reparamS2` / normal rescaling.
2. **Section 2 (`exists_step3_orientedSeparatedPartners_c7`)**: Given `D : Step3GeometricDualPackage_A7`
   (with chosen regularity `hreg`), `Col : Step3OuterCollarAvoidingDuals_A7`, injective attaching
   spheres, and prescribed signs `(targetSign, targetFrameSign)`, aligns each attaching dual to
   `southPoleS2`, straightens offset pole hits, separates every finite incidence fiber
   `{k | Col.pairY k = j}` into pairwise disjoint normal-fiber sub-disks, and orients both
   transverse crossing sign and intrinsic 4D framing sign independently.
3. **Section 3 (`exists_step3_genericPartnerFamily_c7`)**: Using countable induction over `Col.χ`
   inside locally finite compact perturbation carriers `U_car k ∩ Ocolᶜ`, applies
   `exists_annular_generic_rel_southPole_4d` + `exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d`
   to produce `(G₀, v₁, v₂, r₀, δ_zone)` with all self-, mutual-, disc-, and cross-partner
   intersections finite, transverse, cancelling in opposite-sign pairs, and pushed into the
   retained caps for every Möbius scale `0 < δ ≤ δ_zone k`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Classical

/-! ## Section 1 — Transverse Signs, Möbius Zone Control, Frame-Sign Invariance, and Reparam Transport -/

section Helpers

lemma manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_c7
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hEq : α x = β y) (htr : IsManifoldTransverseAt 4 α β x y) :
    manifoldTransverseSign4D orient α β x y ≠ 0 := by
  let e := chartAt Euc4 (α x)
  have hcs := orient.chartSign_eq_pm_one e
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x)) (α x) (mem_chart_source _ _)
  have hcs_ne : orient.chartSign e (α x) ≠ 0 := by rcases hcs with h | h <;> simp [h]
  have hdet : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap ≠ 0 :=
    (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).mpr (htr hEq)
  unfold manifoldTransverseSign4D transverseSign
  dsimp only
  apply mul_ne_zero hcs_ne
  change (if 0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap then (1 : ℤ)
    else if LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap < 0 then -1 else 0) ≠ 0
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  · simp [hlt, not_lt_of_ge hlt.le]
  · simp [hgt]

lemma manifoldTransverseSign4D_ne_zero_of_stereo_A7_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (F G : AnnularCInfFramedSphere M ∅) (s t : SphereS2)
    (hEq : F.core s = G.core t)
    (htr : IsManifoldTransverseAt 4
      (fun u : Euc 2 => F.extMap (sphereReflectTo s (sphereS2HemispherePlus u), 0))
      (fun v : Euc 2 => G.extMap (sphereReflectTo t (sphereS2HemispherePlus v), 0)) 0 0) :
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D F s) (annularSphereLocalCoreMap4D G t)
      (sphereLocalCoord4D s) (sphereLocalCoord4D t) ≠ 0 := by
  have hzero : sphereS2HemispherePlus 0 = Core.northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, Core.northPoleS2, stereoDenom]
  have hs0 : (⟨sphereReflectTo s (sphereS2HemispherePlus 0),
      sphereReflectTo_mem_sphere s (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) = s :=
    Subtype.ext (by change sphereReflectTo s (sphereS2HemispherePlus 0) = s.1; rw [hzero, sphereReflectTo_northPole])
  have ht0 : (⟨sphereReflectTo t (sphereS2HemispherePlus 0),
      sphereReflectTo_mem_sphere t (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) = t :=
    Subtype.ext (by change sphereReflectTo t (sphereS2HemispherePlus 0) = t.1; rw [hzero, sphereReflectTo_northPole])
  have hFs0 : F.extMap (sphereReflectTo s (sphereS2HemispherePlus 0), 0) = F.core s := by
    have h1 : sphereReflectTo s (sphereS2HemispherePlus 0) = s.1 := congrArg Subtype.val hs0
    rw [h1]; exact F.extMap_eq s ⟨0, mem_closedBall_self zero_le_one⟩
  have hGt0 : G.extMap (sphereReflectTo t (sphereS2HemispherePlus 0), 0) = G.core t := by
    have h1 : sphereReflectTo t (sphereS2HemispherePlus 0) = t.1 := congrArg Subtype.val ht0
    rw [h1]; exact G.extMap_eq t ⟨0, mem_closedBall_self zero_le_one⟩
  have hsgn0 := manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_c7 orient (hFs0.trans (hEq.trans hGt0.symm)) htr
  obtain ⟨εF, hεF, hF_sgn⟩ := annular_sphere_plus_constant_sign_A7 s
  obtain ⟨εG, hεG, hG_sgn⟩ := annular_sphere_plus_constant_sign_A7 t
  have h1 := hF_sgn orient F (fun v : Euc 2 => G.extMap (sphereReflectTo t (sphereS2HemispherePlus v), 0)) 0 0
    (by rw [hs0, hGt0]; exact hEq)
  rw [hs0] at h1
  have h2 := hG_sgn orient G (annularSphereLocalCoreMap4D F s) 0 (sphereLocalCoord4D s)
    (by rw [ht0]; change G.core t = annularLocalCoreMap4D F s (sphereLocalCoord4D s)
        rw [annularLocalCoreMap4D_apply_coord]; exact hEq.symm)
  rw [ht0] at h2
  have hsw1 := manifoldTransverseSign4D_swap orient
    (α := annularSphereLocalCoreMap4D F s)
    (β := fun v : Euc 2 => G.extMap (sphereReflectTo t (sphereS2HemispherePlus v), 0))
    (x := sphereLocalCoord4D s) (y := 0)
    (by change annularLocalCoreMap4D F s (sphereLocalCoord4D s) = _; rw [annularLocalCoreMap4D_apply_coord, hGt0]; exact hEq)
  have hsw2 := manifoldTransverseSign4D_swap orient
    (α := annularSphereLocalCoreMap4D F s) (β := annularSphereLocalCoreMap4D G t)
    (x := sphereLocalCoord4D s) (y := sphereLocalCoord4D t)
    (by change annularLocalCoreMap4D F s (sphereLocalCoord4D s) = annularLocalCoreMap4D G t (sphereLocalCoord4D t)
        rw [annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]; exact hEq)
  rw [h1, ← hsw1, h2, hsw2] at hsgn0
  exact right_ne_zero_of_mul (right_ne_zero_of_mul hsgn0)

lemma mobiusBoostZ_southPole_c7 {μ : ℝ} (hμ : |μ| < 1) :
    mobiusBoostZ μ southPoleS2.1 = southPoleS2.1 := by
  have hden : 1 + μ * (-1 : ℝ) ≠ 0 := by linarith [(abs_lt.mp hμ).2]
  ext i; fin_cases i
  · simp [mobiusBoostZ, southPoleS2]
  · simp [mobiusBoostZ, southPoleS2]
  · change ((-1 : ℝ) + μ) / (1 + μ * (-1 : ℝ)) = -1
    rw [div_eq_iff hden]; ring

lemma mobiusBoostZ_reflectZ_c7 (μ : ℝ) (w : Euc 3) :
    reflectZEuc3CLE (mobiusBoostZ (-μ) w) = mobiusBoostZ μ (reflectZEuc3CLE w) := by
  ext i; fin_cases i
  · change Real.sqrt (1 - (-μ) ^ 2) * w 0 / (1 + (-μ) * w 2) =
      Real.sqrt (1 - μ ^ 2) * w 0 / (1 + μ * (-w 2))
    rw [neg_sq]; congr 1; ring
  · change Real.sqrt (1 - (-μ) ^ 2) * w 1 / (1 + (-μ) * w 2) =
      Real.sqrt (1 - μ ^ 2) * w 1 / (1 + μ * (-w 2))
    rw [neg_sq]; congr 1; ring
  · change -((w 2 + -μ) / (1 + -μ * w 2)) = (-w 2 + μ) / (1 + μ * -w 2)
    have h1 : 1 + -μ * w 2 = 1 + μ * -w 2 := by ring
    rw [h1, ← neg_div]; congr 1; ring

lemma unitVec3_reflectZ_c7 (w : Euc 3) :
    unitVec3 (reflectZEuc3CLE w) = reflectZEuc3CLE (unitVec3 w) := by
  unfold unitVec3
  rw [reflectZEuc3CLE_norm, map_smul]

lemma sphere_z_gt_neg_one_of_ne_southPole_c7 {y : SphereS2} (hy : y ≠ southPoleS2) :
    -1 < y.1 2 := by
  have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp y.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h
  have hge : -1 ≤ y.1 2 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
  rcases hge.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso; apply hy
    have h0 : y.1 0 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
    have h1 : y.1 1 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
    apply Subtype.ext; ext i; fin_cases i
    · simpa [southPoleS2] using h0
    · simpa [southPoleS2] using h1
    · simpa [southPoleS2] using heq.symm

/-- Pushing any fixed point `y ≠ southPoleS2` out of the excised south cap via `mobiusSouthParam δ`. -/
lemma mobiusSouthParam_zone_of_le_c7 {y : SphereS2} (hy : y ≠ southPoleS2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ w : SphereS2,
        mobiusBoostZ (mobiusSouthParam δ) w.1 = y.1 → -1 / 4 < w.1 2 := by
  have hgt : -1 < y.1 2 := sphere_z_gt_neg_one_of_ne_southPole_c7 hy
  let a : ℝ := 1 + y.1 2
  have ha : 0 < a := by dsimp [a]; linarith
  let δ₀ : ℝ := min 1 (Real.sqrt (a / 4))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  refine ⟨δ₀, hδ₀_pos, min_le_left _ _, fun δ hδ hδle w hw => ?_⟩
  by_contra hle
  push Not at hle
  have hw_ge : -1 ≤ w.1 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
    nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
  have hμ := mobiusSouthParam_abs_lt_one hδ
  have h1d : 0 < 1 + δ ^ 2 := by positivity
  have hden_pos : 0 < 1 + mobiusSouthParam δ * w.1 2 := mobiusBoostZ_denom_pos hμ
  have hy2 : y.1 2 = (w.1 2 + mobiusSouthParam δ) / (1 + mobiusSouthParam δ * w.1 2) :=
    (congrArg (fun z : Euc 3 => z 2) hw).symm
  have ha_eq : a = 2 * δ ^ 2 * (1 + w.1 2) / ((1 - w.1 2) + δ ^ 2 * (1 + w.1 2)) := by
    have hden_alg : 1 + mobiusSouthParam δ * w.1 2 = ((1 - w.1 2) + δ ^ 2 * (1 + w.1 2)) / (1 + δ ^ 2) := by
      unfold mobiusSouthParam; field_simp [h1d.ne']; ring
    have hpos_d : 0 < (1 - w.1 2) + δ ^ 2 * (1 + w.1 2) := by nlinarith
    dsimp only [a]; rw [hy2, hden_alg]
    unfold mobiusSouthParam
    field_simp [h1d.ne', hpos_d.ne']
    ring
  have hpos_d : (5 / 4 : ℝ) ≤ (1 - w.1 2) + δ ^ 2 * (1 + w.1 2) := by nlinarith
  have ha_le : a ≤ 2 * δ ^ 2 := by
    rw [ha_eq, div_le_iff₀ (by linarith)]
    nlinarith
  have hδ_sq : δ ^ 2 ≤ a / 4 := by
    have h1 : δ ≤ Real.sqrt (a / 4) := hδle.trans (min_le_right _ _)
    have h2 : δ ^ 2 ≤ (Real.sqrt (a / 4)) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by positivity)] at h2
  linarith

/-- Uniform `δ₀ ∈ (0, 1]` pushing every point of a finite set `S ⊆ SphereS2 \ {southPoleS2}` into `-1/4 < z`. -/
lemma exists_delta_zone_of_finite_c7 {S : Set SphereS2} (hS : S.Finite) (hsp : southPoleS2 ∉ S) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ₀ → ∀ w : SphereS2,
        (⟨mobiusBoostZ (mobiusSouthParam δ) w.1,
          mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one hδ) w⟩ : SphereS2) ∈ S →
        -1 / 4 < w.1 2 := by
  have hex : ∀ y : S, ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ w : SphereS2,
        mobiusBoostZ (mobiusSouthParam δ) w.1 = y.1.1 → -1 / 4 < w.1 2 := fun y =>
    mobiusSouthParam_zone_of_le_c7 (fun h => hsp (h ▸ y.2))
  choose d hd_pos hd_le1 hd_spec using hex
  let : Fintype S := hS.fintype
  let δ₀ : ℝ := Finset.univ.fold min (1 : ℝ) d
  have hδ₀_pos : 0 < δ₀ := by
    have hf : ∀ s : Finset S, 0 < s.fold min (1 : ℝ) d := fun s => by
      induction s using Finset.induction with
      | empty => exact one_pos
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hd_pos a) ih
    exact hf Finset.univ
  have hδ₀_le1 : δ₀ ≤ 1 := by
    have hf : ∀ s : Finset S, s.fold min (1 : ℝ) d ≤ 1 := fun s => by
      induction s using Finset.induction with
      | empty => exact le_rfl
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact hf Finset.univ
  have hδ₀_le (y : S) : δ₀ ≤ d y := by
    have hf : ∀ s : Finset S, y ∈ s → s.fold min (1 : ℝ) d ≤ d y := fun s hy => by
      induction s using Finset.induction with
      | empty => exact (Finset.notMem_empty _ hy).elim
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hy with rfl | hm
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hm)
    exact hf Finset.univ (Finset.mem_univ y)
  refine ⟨δ₀, hδ₀_pos, hδ₀_le1, fun δ hδ hδle w hw => ?_⟩
  exact hd_spec ⟨_, hw⟩ δ hδ (hδle.trans (hδ₀_le ⟨_, hw⟩)) w rfl

private lemma step3AnnularFrameSign_shiftFrame_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    (hreg : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (w, v)) ∘ annularSphereLocalFramedMap4D G w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (v₀ : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v₀‖ + r ≤ 1) (w : SphereS2) (v : ClosedD2) :
    step3AnnularFrameSign orient (G.shiftFrame v₀ r hr hb) w v =
      step3AnnularFrameSign orient G w ⟨0, mem_closedBall_self zero_le_one⟩ := by
  let G' := G.shiftFrame v₀ r hr hb
  let v' : ClosedD2 := ⟨v₀ + r • v.1, by
    rw [mem_closedBall_zero_iff]
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    calc ‖v₀ + r • v.1‖ ≤ ‖v₀‖ + ‖r • v.1‖ := norm_add_le _ _
      _ = ‖v₀‖ + r * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ ≤ ‖v₀‖ + r * 1 := by nlinarith
      _ ≤ 1 := by linarith⟩
  have hfr : G'.framing (w, v) = G.framing (w, v') := rfl
  let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4PrjL_A6 z, v₀ + r • euc4PrjR_A6 z)
  let L : Euc4 →L[ℝ] Euc4 :=
    euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.id ℝ (Euc 2)).comp euc4PrjL_A6).prod ((r • ContinuousLinearMap.id ℝ (Euc 2)).comp euc4PrjR_A6))
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
  have hTz : T z₀ = euc2ProdToEuc4 (sphereLocalCoord4D w, v'.1) := by
    dsimp only [T, z₀, v']; rw [euc4PrjL_A6_apply, euc4PrjR_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hTfd : HasFDerivAt T L z₀ := by
    have h2 : HasFDerivAt (fun z : Euc4 => v₀ + r • euc4PrjR_A6 z)
        ((r • ContinuousLinearMap.id ℝ (Euc 2)).comp euc4PrjR_A6) z₀ :=
      ((euc4PrjR_A6.hasFDerivAt.const_smul r).const_add v₀).congr_fderiv (by ext x; simp)
    exact euc4ToEuc2ProdCLE_A6.symm.hasFDerivAt.comp z₀ (euc4PrjL_A6.hasFDerivAt.prodMk h2)
  have hdetL : LinearMap.det L.toLinearMap = r ^ 2 := by
    rw [step3_capFrameCoord_det]
    have hid : (ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap = LinearMap.id := rfl
    rw [hid, LinearMap.det_id, one_mul]
    change LinearMap.det (r • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = r ^ 2
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
  have hcomp : chartAt Euc4 (G'.framing (w, v)) ∘ annularSphereLocalFramedMap4D G' w =
      (chartAt Euc4 (G.framing (w, v')) ∘ annularSphereLocalFramedMap4D G w) ∘ T := by
    funext z
    rw [hfr]
    change chartAt Euc4 (G.framing (w, v'))
        (G.extMap (sphereLocalParam4D w (euc4ToEuc2Prod z).1, v₀ + r • (euc4ToEuc2Prod z).2)) =
      chartAt Euc4 (G.framing (w, v'))
        (G.extMap (sphereLocalParam4D w (euc4ToEuc2Prod (T z)).1, (euc4ToEuc2Prod (T z)).2))
    dsimp only [T]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4PrjL_A6_apply, euc4PrjR_A6_apply]
  have hdiff : DifferentiableAt ℝ (chartAt Euc4 (G.framing (w, v')) ∘ annularSphereLocalFramedMap4D G w) (T z₀) := by
    rw [hTz]
    have hpt : annularSphereLocalFramedMap4D G w (euc2ProdToEuc4 (sphereLocalCoord4D w, v'.1)) = G.framing (w, v') := by
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact G.extMap_eq w v'
    have hsrc : annularSphereLocalFramedMap4D G w (euc2ProdToEuc4 (sphereLocalCoord4D w, v'.1)) ∈
        (chartAt Euc4 (G.framing (w, v'))).source := by rw [hpt]; exact mem_chart_source _ _
    have hc := (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (n := ∞) (x := G.framing (w, v'))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds hsrc)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (contMDiff_annularSphereLocalFramedMap4D G w).contMDiffAt)).differentiableAt (by simp)
  have hdet_eq : step3FrameDet G' w v = step3FrameDet G w v' * r ^ 2 := by
    unfold step3FrameDet
    rw [hcomp, (hdiff.hasFDerivAt.comp z₀ hTfd).fderiv, hTz]
    change LinearMap.det ((fderiv ℝ (chartAt Euc4 (G.framing (w, v')) ∘ annularSphereLocalFramedMap4D G w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v'.1))).toLinearMap.comp L.toLinearMap) = _
    rw [LinearMap.det_comp, hdetL]
  rw [step3AnnularFrameSign_eq_det orient G' w v (G.shiftFrame_bijective_fderiv hreg v₀ r hr hb w v),
    step3AnnularFrameSign_const orient G hreg w w ⟨0, mem_closedBall_self zero_le_one⟩ v',
    step3AnnularFrameSign_eq_det orient G w v' (hreg w v'), hfr, hdet_eq]
  have hpos_iff : 0 < step3FrameDet G w v' * r ^ 2 ↔ 0 < step3FrameDet G w v' :=
    mul_pos_iff_of_pos_right (sq_pos_of_pos hr)
  simp [hpos_iff]

private lemma step3AnnularFrameSign_reparamS2_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    (hreg : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (w, v)) ∘ annularSphereLocalFramedMap4D G w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (Φ : SmoothS2Diffeo) (w : SphereS2) (v : ClosedD2) :
    step3AnnularFrameSign orient (G.reparamS2 Φ) w v =
      step3AnnularFrameSign orient G (Φ.toHomeomorph w) v := by
  let x₁ := Φ.toHomeomorph w
  obtain ⟨τ, hτ_pt, hτ_cd, hτ_det, hτ_ev⟩ := Φ.local_pos_diffeo w
  let T : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (τ (euc4PrjL_A6 z), euc4PrjR_A6 z)
  let L : Euc4 →L[ℝ] Euc4 :=
    euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
      (((fderiv ℝ τ (sphereLocalCoord4D w)).comp euc4PrjL_A6).prod
       ((ContinuousLinearMap.id ℝ (Euc 2)).comp euc4PrjR_A6))
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
  have hTz : T z₀ = euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1) := by
    dsimp only [T, z₀]; rw [euc4PrjL_A6_apply, euc4PrjR_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4, hτ_pt]; rfl
  have hTfd : HasFDerivAt T L z₀ := by
    have h1 : HasFDerivAt (fun z : Euc4 => τ (euc4PrjL_A6 z))
        ((fderiv ℝ τ (sphereLocalCoord4D w)).comp euc4PrjL_A6) z₀ := by
      have hτf : HasFDerivAt τ (fderiv ℝ τ (sphereLocalCoord4D w)) (euc4PrjL_A6 z₀) := by
        rw [show euc4PrjL_A6 z₀ = sphereLocalCoord4D w by dsimp only [z₀]; rw [euc4PrjL_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4]]
        exact (hτ_cd.differentiableAt (by simp)).hasFDerivAt
      exact hτf.comp z₀ euc4PrjL_A6.hasFDerivAt
    exact euc4ToEuc2ProdCLE_A6.symm.hasFDerivAt.comp z₀ (h1.prodMk euc4PrjR_A6.hasFDerivAt)
  have hdetL : LinearMap.det L.toLinearMap = LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w)).toLinearMap := by
    rw [step3_capFrameCoord_det]
    have hid : (ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap = LinearMap.id := rfl
    rw [hid, LinearMap.det_id, mul_one]
  have hev : (chartAt Euc4 ((G.reparamS2 Φ).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G.reparamS2 Φ) w) =ᶠ[𝓝 z₀]
      ((chartAt Euc4 (G.framing (x₁, v)) ∘ annularSphereLocalFramedMap4D G x₁) ∘ T) := by
    have hpre : ∀ᶠ z in 𝓝 z₀, Φ.toFun (sphereLocalParam4D w (euc4PrjL_A6 z)) =
        sphereLocalParam4D x₁ (τ (euc4PrjL_A6 z)) := by
      have hval : euc4PrjL_A6 z₀ = sphereLocalCoord4D w := by
        dsimp only [z₀]; rw [euc4PrjL_A6_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact euc4PrjL_A6.continuous.continuousAt.eventually (hval ▸ hτ_ev)
    filter_upwards [hpre] with z hz
    change chartAt Euc4 (G.framing (x₁, v))
        (G.extMap (Φ.toFun (unitVec3 (sphereLocalParam4D w (euc4PrjL_A6 z))), euc4PrjR_A6 z)) =
      chartAt Euc4 (G.framing (x₁, v))
        (G.extMap (sphereLocalParam4D x₁ (euc4ToEuc2Prod (T z)).1, (euc4ToEuc2Prod (T z)).2))
    rw [unitVec3_of_mem_sphere (sphereLocalParam4D_mem_sphere w (euc4PrjL_A6 z)), hz]
    dsimp only [T]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hdiff : DifferentiableAt ℝ (chartAt Euc4 (G.framing (x₁, v)) ∘ annularSphereLocalFramedMap4D G x₁) (T z₀) := by
    rw [hTz]
    have hpt : annularSphereLocalFramedMap4D G x₁ (euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1)) = G.framing (x₁, v) := by
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact G.extMap_eq x₁ v
    have hsrc : annularSphereLocalFramedMap4D G x₁ (euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1)) ∈
        (chartAt Euc4 (G.framing (x₁, v))).source := by rw [hpt]; exact mem_chart_source _ _
    have hc := (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (n := ∞) (x := G.framing (x₁, v))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds hsrc)
    exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (contMDiff_annularSphereLocalFramedMap4D G x₁).contMDiffAt)).differentiableAt (by simp)
  have hdet_eq : step3FrameDet (G.reparamS2 Φ) w v =
      step3FrameDet G x₁ v * LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w)).toLinearMap := by
    unfold step3FrameDet
    rw [hev.fderiv_eq, (hdiff.hasFDerivAt.comp z₀ hTfd).fderiv, hTz]
    change LinearMap.det ((fderiv ℝ (chartAt Euc4 (G.framing (x₁, v)) ∘ annularSphereLocalFramedMap4D G x₁)
      (euc2ProdToEuc4 (sphereLocalCoord4D x₁, v.1))).toLinearMap.comp L.toLinearMap) = _
    rw [LinearMap.det_comp, hdetL]
  rw [step3AnnularFrameSign_eq_det orient (G.reparamS2 Φ) w v (G.reparamS2_bijective_fderiv Φ hreg w v),
    step3AnnularFrameSign_eq_det orient G x₁ v (hreg x₁ v), hdet_eq]
  have hpos_iff : 0 < step3FrameDet G x₁ v * LinearMap.det (fderiv ℝ τ (sphereLocalCoord4D w)).toLinearMap ↔
      0 < step3FrameDet G x₁ v := mul_pos_iff_of_pos_right hτ_det
  change orient.chartSign (chartAt Euc4 (G.framing (x₁, v))) (G.framing (x₁, v)) * _ = _
  simp [hpos_iff]

private lemma step3AnnularFrameSign_eq_of_local_extMap_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (G₁ G₂ : AnnularCInfFramedSphere M K)
    (w : SphereS2) (v : ClosedD2)
    (hreg₁ : Function.Bijective (fderiv ℝ (chartAt Euc4 (G₁.framing (w, v)) ∘ annularSphereLocalFramedMap4D G₁ w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hreg₂ : Function.Bijective (fderiv ℝ (chartAt Euc4 (G₂.framing (w, v)) ∘ annularSphereLocalFramedMap4D G₂ w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hfr : G₁.framing (w, v) = G₂.framing (w, v))
    (hev : annularSphereLocalFramedMap4D G₁ w =ᶠ[𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))]
      annularSphereLocalFramedMap4D G₂ w) :
    step3AnnularFrameSign orient G₁ w v = step3AnnularFrameSign orient G₂ w v := by
  rw [step3AnnularFrameSign_eq_det orient G₁ w v hreg₁,
    step3AnnularFrameSign_eq_det orient G₂ w v hreg₂, hfr]
  congr 1
  have hdet : step3FrameDet G₁ w v = step3FrameDet G₂ w v := by
    unfold step3FrameDet; rw [hfr]
    have hcomp : (chartAt Euc4 (G₂.framing (w, v)) ∘ annularSphereLocalFramedMap4D G₁ w) =ᶠ[𝓝 _]
        (chartAt Euc4 (G₂.framing (w, v)) ∘ annularSphereLocalFramedMap4D G₂ w) := hev.fun_comp _
    rw [hcomp.fderiv_eq]
  rw [hdet]

lemma annular_reparamS2_shiftFrame_extMap_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) (Φ : SmoothS2Diffeo)
    (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1) (p : Euc 3 × Euc 2) :
    ((G.reparamS2 Φ).shiftFrame v r hr hb).extMap p =
      ((G.shiftFrame v r hr hb).reparamS2 Φ).extMap p := rfl

lemma annular_reparamS2_shiftFrame_core_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) (Φ : SmoothS2Diffeo)
    (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1) (w : SphereS2) :
    ((G.reparamS2 Φ).shiftFrame v r hr hb).core w =
      ((G.shiftFrame v r hr hb).reparamS2 Φ).core w := rfl

lemma annular_reparamS2_shiftFrame_reverseOrientZ4D_extMap_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K)
    {μ : ℝ} (Φ_pos Φ_neg : SmoothS2Diffeo)
    (hΦp : ∀ w, Φ_pos.toFun w = mobiusBoostZ μ w)
    (hΦn : ∀ w, Φ_neg.toFun w = mobiusBoostZ (-μ) w)
    (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1) (p : Euc 3 × Euc 2) :
    (((G.reparamS2 Φ_pos).shiftFrame v r hr hb).reverseOrientZ4D).extMap p =
      ((((G.shiftFrame v r hr hb).reverseOrientZ4D).reparamS2 Φ_neg)).extMap p := by
  change G.extMap (Φ_pos.toFun (unitVec3 (reflectZEuc3CLE p.1)), v + r • reflectV0Euc2CLE p.2) =
    G.extMap (reflectZEuc3CLE (Φ_neg.toFun (unitVec3 p.1)), v + r • reflectV0Euc2CLE p.2)
  rw [hΦp, hΦn, unitVec3_reflectZ_c7, mobiusBoostZ_reflectZ_c7]

lemma annular_reparamS2_shiftFrame_reverseOrientZ4D_core_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K)
    {μ : ℝ} (Φ_pos Φ_neg : SmoothS2Diffeo)
    (hΦp : ∀ w, Φ_pos.toFun w = mobiusBoostZ μ w)
    (hΦn : ∀ w, Φ_neg.toFun w = mobiusBoostZ (-μ) w)
    (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1) (w : SphereS2) :
    (((G.reparamS2 Φ_pos).shiftFrame v r hr hb).reverseOrientZ4D).core w =
      ((((G.shiftFrame v r hr hb).reverseOrientZ4D).reparamS2 Φ_neg)).core w := by
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  change (((G.reparamS2 Φ_pos).shiftFrame v r hr hb).reverseOrientZ4D).framing (w, z₀) =
    ((((G.shiftFrame v r hr hb).reverseOrientZ4D).reparamS2 Φ_neg)).framing (w, z₀)
  rw [← (((G.reparamS2 Φ_pos).shiftFrame v r hr hb).reverseOrientZ4D).extMap_eq w z₀,
    ← ((((G.shiftFrame v r hr hb).reverseOrientZ4D).reparamS2 Φ_neg)).extMap_eq w z₀]
  exact annular_reparamS2_shiftFrame_reverseOrientZ4D_extMap_c7 G Φ_pos Φ_neg hΦp hΦn v r hr hb (w.1, 0)

lemma annular_shiftFrame_radius_core_eq_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) (v : Euc 2)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hb₁ : ‖v‖ + r₁ ≤ 1) (hb₂ : ‖v‖ + r₂ ≤ 1) :
    (G.shiftFrame v r₁ hr₁ hb₁).core = (G.shiftFrame v r₂ hr₂ hb₂).core := by
  ext w
  change G.framing (w, ⟨v + r₁ • 0, _⟩) = G.framing (w, ⟨v + r₂ • 0, _⟩)
  congr 1; exact Prod.ext rfl (Subtype.ext (by simp))

lemma annular_shiftFrame_radius_localCoreMap_eq_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) (v : Euc 2)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hb₁ : ‖v‖ + r₁ ≤ 1) (hb₂ : ‖v‖ + r₂ ≤ 1)
    (w : SphereS2) :
    annularSphereLocalCoreMap4D (G.shiftFrame v r₁ hr₁ hb₁) w =
      annularSphereLocalCoreMap4D (G.shiftFrame v r₂ hr₂ hb₂) w := by
  funext u
  change G.extMap (sphereLocalParam4D w u, v + r₁ • 0) = G.extMap (sphereLocalParam4D w u, v + r₂ • 0)
  simp

lemma annular_shiftFrame_reverseOrientZ4D_radius_core_eq_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) (v : Euc 2)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hb₁ : ‖v‖ + r₁ ≤ 1) (hb₂ : ‖v‖ + r₂ ≤ 1) :
    (G.shiftFrame v r₁ hr₁ hb₁).reverseOrientZ4D.core =
      (G.shiftFrame v r₂ hr₂ hb₂).reverseOrientZ4D.core := by
  ext w
  change G.framing (reflectZSphereS2 w, ⟨v + r₁ • reflectV0Euc2CLE 0, _⟩) =
    G.framing (reflectZSphereS2 w, ⟨v + r₂ • reflectV0Euc2CLE 0, _⟩)
  congr 1; exact Prod.ext rfl (Subtype.ext (by simp [reflectV0Euc2CLE_zero]))

lemma annular_shiftFrame_reverseOrientZ4D_radius_localCoreMap_eq_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K) (v : Euc 2)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hb₁ : ‖v‖ + r₁ ≤ 1) (hb₂ : ‖v‖ + r₂ ≤ 1)
    (w : SphereS2) :
    annularSphereLocalCoreMap4D (G.shiftFrame v r₁ hr₁ hb₁).reverseOrientZ4D w =
      annularSphereLocalCoreMap4D (G.shiftFrame v r₂ hr₂ hb₂).reverseOrientZ4D w := by
  funext u
  change G.extMap (reflectZEuc3CLE (sphereLocalParam4D w u), v + r₁ • reflectV0Euc2CLE 0) =
    G.extMap (reflectZEuc3CLE (sphereLocalParam4D w u), v + r₂ • reflectV0Euc2CLE 0)
  simp [reflectV0Euc2CLE_zero]

lemma annular_pairInter_reparamS2_right_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (T G : AnnularCInfFramedSphere M ∅) (Φ : SmoothS2Diffeo)
    (hfin : {q : SphereS2 × SphereS2 | T.core q.1 = G.core q.2}.Finite)
    (htr : ∀ q : SphereS2 × SphereS2, T.core q.1 = G.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1)
        (annularSphereLocalCoreMap4D G q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin' : {q : SphereS2 × SphereS2 | T.core q.1 = (G.reparamS2 Φ).core q.2}.Finite,
      (∀ q : SphereS2 × SphereS2, T.core q.1 = (G.reparamS2 Φ).core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1)
          (annularSphereLocalCoreMap4D (G.reparamS2 Φ) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      annularAlgInter orient T (G.reparamS2 Φ) hfin' = annularAlgInter orient T G hfin := by
  let e : {q : SphereS2 × SphereS2 | T.core q.1 = (G.reparamS2 Φ).core q.2} ≃
      {q : SphereS2 × SphereS2 | T.core q.1 = G.core q.2} :=
    { toFun := fun q => ⟨(q.1.1, Φ.toHomeomorph q.1.2), q.2⟩
      invFun := fun q => ⟨(q.1.1, Φ.toHomeomorph.symm q.1.2), by
        change T.core q.1.1 = G.core (Φ.toHomeomorph (Φ.toHomeomorph.symm q.1.2))
        rw [Φ.toHomeomorph.apply_symm_apply]; exact q.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (Φ.toHomeomorph.symm_apply_apply q.1.2))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (Φ.toHomeomorph.apply_symm_apply q.1.2)) }
  let : Finite {q : SphereS2 × SphereS2 | T.core q.1 = G.core q.2} := hfin.to_subtype
  have hfin' : {q : SphereS2 × SphereS2 | T.core q.1 = (G.reparamS2 Φ).core q.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  refine ⟨hfin', fun q hq => ?_, ?_⟩
  · have hEq : annularSphereLocalCoreMap4D T q.1 (sphereLocalCoord4D q.1) = G.core (Φ.toHomeomorph q.2) := by
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq
    rw [manifoldTransverseSign4D_annular_reparamS2_right orient (annularSphereLocalCoreMap4D T q.1) G Φ
      (sphereLocalCoord4D q.1) q.2 hEq]
    exact htr (q.1, Φ.toHomeomorph q.2) hq
  · let : Fintype {q : SphereS2 × SphereS2 | T.core q.1 = (G.reparamS2 Φ).core q.2} := hfin'.fintype
    let : Fintype {q : SphereS2 × SphereS2 | T.core q.1 = G.core q.2} := hfin.fintype
    unfold annularAlgInter
    refine Fintype.sum_equiv e _ _ fun q => ?_
    have hEq : annularSphereLocalCoreMap4D T q.1.1 (sphereLocalCoord4D q.1.1) = G.core (Φ.toHomeomorph q.1.2) := by
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact q.2
    exact manifoldTransverseSign4D_annular_reparamS2_right orient (annularSphereLocalCoreMap4D T q.1.1) G Φ
      (sphereLocalCoord4D q.1.1) q.1.2 hEq

lemma annular_pairInter_reparamS2_both_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (F G : AnnularCInfFramedSphere M ∅) (Φ₁ Φ₂ : SmoothS2Diffeo)
    (hfin : {q : SphereS2 × SphereS2 | F.core q.1 = G.core q.2}.Finite)
    (htr : ∀ q : SphereS2 × SphereS2, F.core q.1 = G.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D F q.1)
        (annularSphereLocalCoreMap4D G q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin' : {q : SphereS2 × SphereS2 | (F.reparamS2 Φ₁).core q.1 = (G.reparamS2 Φ₂).core q.2}.Finite,
      (∀ q : SphereS2 × SphereS2, (F.reparamS2 Φ₁).core q.1 = (G.reparamS2 Φ₂).core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (F.reparamS2 Φ₁) q.1)
          (annularSphereLocalCoreMap4D (G.reparamS2 Φ₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      annularAlgInter orient (F.reparamS2 Φ₁) (G.reparamS2 Φ₂) hfin' = annularAlgInter orient F G hfin := by
  obtain ⟨hfin1, htr1, hsum1⟩ := annular_pairInter_reparamS2_right_c7 orient F G Φ₂ hfin htr
  have hfin1s : {q : SphereS2 × SphereS2 | (G.reparamS2 Φ₂).core q.1 = F.core q.2}.Finite := by
    let e : {q : SphereS2 × SphereS2 | F.core q.1 = (G.reparamS2 Φ₂).core q.2} ≃
        {q : SphereS2 × SphereS2 | (G.reparamS2 Φ₂).core q.1 = F.core q.2} :=
      { toFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
        invFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let : Finite _ := hfin1.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)
  have htr1s : ∀ q : SphereS2 × SphereS2, (G.reparamS2 Φ₂).core q.1 = F.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.reparamS2 Φ₂) q.1)
        (annularSphereLocalCoreMap4D F q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
    intro q hq
    rw [manifoldTransverseSign4D_swap_s3b orient
      (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm)]
    exact htr1 (q.2, q.1) hq.symm
  obtain ⟨hfin2, htr2, hsum2⟩ := annular_pairInter_reparamS2_right_c7 orient (G.reparamS2 Φ₂) F Φ₁ hfin1s htr1s
  have hfin' : {q : SphereS2 × SphereS2 | (F.reparamS2 Φ₁).core q.1 = (G.reparamS2 Φ₂).core q.2}.Finite := by
    let e : {q : SphereS2 × SphereS2 | (G.reparamS2 Φ₂).core q.1 = (F.reparamS2 Φ₁).core q.2} ≃
        {q : SphereS2 × SphereS2 | (F.reparamS2 Φ₁).core q.1 = (G.reparamS2 Φ₂).core q.2} :=
      { toFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
        invFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let : Finite _ := hfin2.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)
  refine ⟨hfin', fun q hq => ?_, ?_⟩
  · rw [manifoldTransverseSign4D_swap_s3b orient
      (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm)]
    exact htr2 (q.2, q.1) hq.symm
  · rw [annularAlgInter_comm_A7 orient (G.reparamS2 Φ₂) (F.reparamS2 Φ₁) hfin2 hfin', hsum2,
      annularAlgInter_comm_A7 orient F (G.reparamS2 Φ₂) hfin1 hfin1s, hsum1]

lemma annular_selfInter_reparamS2_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (G : AnnularCInfFramedSphere M ∅) (Φ : SmoothS2Diffeo)
    (hfin : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2}.Finite)
    (htr : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → G.core q.1 = G.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G q.1)
        (annularSphereLocalCoreMap4D G q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin' : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.reparamS2 Φ).core q.1 = (G.reparamS2 Φ).core q.2}.Finite,
      (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (G.reparamS2 Φ).core q.1 = (G.reparamS2 Φ).core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.reparamS2 Φ) q.1)
          (annularSphereLocalCoreMap4D (G.reparamS2 Φ) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.reparamS2 Φ).core q.1 = (G.reparamS2 Φ).core q.2} := hfin'.fintype
       letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2} := hfin.fintype
       (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.reparamS2 Φ).core q.1 = (G.reparamS2 Φ).core q.2},
         manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.reparamS2 Φ) q.1.1)
           (annularSphereLocalCoreMap4D (G.reparamS2 Φ) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
       (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2},
         manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G q.1.1)
           (annularSphereLocalCoreMap4D G q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))) := by
  let e : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.reparamS2 Φ).core q.1 = (G.reparamS2 Φ).core q.2} ≃
      {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.core q.1 = G.core q.2} :=
    { toFun := fun q => ⟨(Φ.toHomeomorph q.1.1, Φ.toHomeomorph q.1.2),
        ⟨fun h => q.2.1 (Φ.toHomeomorph.injective h), q.2.2⟩⟩
      invFun := fun q => ⟨(Φ.toHomeomorph.symm q.1.1, Φ.toHomeomorph.symm q.1.2),
        ⟨fun h => q.2.1 (Φ.toHomeomorph.symm.injective h), by
          change G.core (Φ.toHomeomorph (Φ.toHomeomorph.symm q.1.1)) =
            G.core (Φ.toHomeomorph (Φ.toHomeomorph.symm q.1.2))
          rw [Φ.toHomeomorph.apply_symm_apply, Φ.toHomeomorph.apply_symm_apply]; exact q.2.2⟩⟩
      left_inv := fun q => Subtype.ext (Prod.ext (Φ.toHomeomorph.symm_apply_apply _) (Φ.toHomeomorph.symm_apply_apply _))
      right_inv := fun q => Subtype.ext (Prod.ext (Φ.toHomeomorph.apply_symm_apply _) (Φ.toHomeomorph.apply_symm_apply _)) }
  let : Finite _ := hfin.to_subtype
  have hfin' : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.reparamS2 Φ).core q.1 = (G.reparamS2 Φ).core q.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  have hpt_sgn (w₁ w₂ : SphereS2) (hEq : (G.reparamS2 Φ).core w₁ = (G.reparamS2 Φ).core w₂) :
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.reparamS2 Φ) w₁)
        (annularSphereLocalCoreMap4D (G.reparamS2 Φ) w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) =
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G (Φ.toHomeomorph w₁))
        (annularSphereLocalCoreMap4D G (Φ.toHomeomorph w₂))
        (sphereLocalCoord4D (Φ.toHomeomorph w₁)) (sphereLocalCoord4D (Φ.toHomeomorph w₂)) := by
    have h1 : annularSphereLocalCoreMap4D (G.reparamS2 Φ) w₁ (sphereLocalCoord4D w₁) = G.core (Φ.toHomeomorph w₂) := by
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact hEq
    rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ G Φ _ w₂ h1]
    have h2 : annularSphereLocalCoreMap4D G (Φ.toHomeomorph w₂) (sphereLocalCoord4D (Φ.toHomeomorph w₂)) =
        annularSphereLocalCoreMap4D (G.reparamS2 Φ) w₁ (sphereLocalCoord4D w₁) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hEq.symm
    rw [manifoldTransverseSign4D_swap_s3b orient h2]
    have h3 : annularSphereLocalCoreMap4D G (Φ.toHomeomorph w₂) (sphereLocalCoord4D (Φ.toHomeomorph w₂)) =
        G.core (Φ.toHomeomorph w₁) := by
      rw [annularSphereLocalCoreMap4D_apply_coord]; exact hEq.symm
    rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ G Φ _ w₁ h3]
    have h4 : annularSphereLocalCoreMap4D G (Φ.toHomeomorph w₁) (sphereLocalCoord4D (Φ.toHomeomorph w₁)) =
        annularSphereLocalCoreMap4D G (Φ.toHomeomorph w₂) (sphereLocalCoord4D (Φ.toHomeomorph w₂)) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hEq
    exact manifoldTransverseSign4D_swap_s3b orient h4
  refine ⟨hfin', fun q hne hq => ?_, ?_⟩
  · rw [hpt_sgn q.1 q.2 hq]
    exact htr (Φ.toHomeomorph q.1, Φ.toHomeomorph q.2) (fun h => hne (Φ.toHomeomorph.injective h)) hq
  · let : Fintype _ := hfin'.fintype
    let : Fintype _ := hfin.fintype
    exact Fintype.sum_equiv e _ _ fun q => hpt_sgn q.1.1 q.1.2 q.2.2

lemma disc_annularInter_reparamS2_right_c7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K_D : Set M} {b : FramedDiskBoundary M K_D}
    (F : CInfFramedDisc b) (G : AnnularCInfFramedSphere M ∅) (Φ : SmoothS2Diffeo)
    (hfin : {q : ClosedD2 × SphereS2 | F.core q.1 = G.core q.2}.Finite)
    (htr : ∀ q : ClosedD2 × SphereS2, F.core q.1 = G.core q.2 →
      manifoldTransverseSign4D orient (discCoreMap4D F)
        (annularSphereLocalCoreMap4D G q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ hfin' : {q : ClosedD2 × SphereS2 | F.core q.1 = (G.reparamS2 Φ).core q.2}.Finite,
      (∀ q : ClosedD2 × SphereS2, F.core q.1 = (G.reparamS2 Φ).core q.2 →
        manifoldTransverseSign4D orient (discCoreMap4D F)
          (annularSphereLocalCoreMap4D (G.reparamS2 Φ) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
      (letI : Fintype {q : ClosedD2 × SphereS2 | F.core q.1 = (G.reparamS2 Φ).core q.2} := hfin'.fintype
       letI : Fintype {q : ClosedD2 × SphereS2 | F.core q.1 = G.core q.2} := hfin.fintype
       (∑ q : {q : ClosedD2 × SphereS2 | F.core q.1 = (G.reparamS2 Φ).core q.2},
         manifoldTransverseSign4D orient (discCoreMap4D F)
           (annularSphereLocalCoreMap4D (G.reparamS2 Φ) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) =
       (∑ q : {q : ClosedD2 × SphereS2 | F.core q.1 = G.core q.2},
         manifoldTransverseSign4D orient (discCoreMap4D F)
           (annularSphereLocalCoreMap4D G q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))) := by
  let e : {q : ClosedD2 × SphereS2 | F.core q.1 = (G.reparamS2 Φ).core q.2} ≃
      {q : ClosedD2 × SphereS2 | F.core q.1 = G.core q.2} :=
    { toFun := fun q => ⟨(q.1.1, Φ.toHomeomorph q.1.2), q.2⟩
      invFun := fun q => ⟨(q.1.1, Φ.toHomeomorph.symm q.1.2), by
        change F.core q.1.1 = G.core (Φ.toHomeomorph (Φ.toHomeomorph.symm q.1.2))
        rw [Φ.toHomeomorph.apply_symm_apply]; exact q.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (Φ.toHomeomorph.symm_apply_apply q.1.2))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (Φ.toHomeomorph.apply_symm_apply q.1.2)) }
  let : Finite _ := hfin.to_subtype
  have hfin' : {q : ClosedD2 × SphereS2 | F.core q.1 = (G.reparamS2 Φ).core q.2}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  have hpt_sgn (u : ClosedD2) (w : SphereS2) (hEq : F.core u = (G.reparamS2 Φ).core w) :
      manifoldTransverseSign4D orient (discCoreMap4D F)
        (annularSphereLocalCoreMap4D (G.reparamS2 Φ) w) u.1 (sphereLocalCoord4D w) =
      manifoldTransverseSign4D orient (discCoreMap4D F)
        (annularSphereLocalCoreMap4D G (Φ.toHomeomorph w)) u.1 (sphereLocalCoord4D (Φ.toHomeomorph w)) := by
    have h1 : discCoreMap4D F u.1 = G.core (Φ.toHomeomorph w) := by
      have hc : discCoreMap4D F u.1 = F.core u := F.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact hc.trans hEq
    exact manifoldTransverseSign4D_annular_reparamS2_right orient (discCoreMap4D F) G Φ u.1 w h1
  refine ⟨hfin', fun q hq => ?_, ?_⟩
  · rw [hpt_sgn q.1 q.2 hq]; exact htr (q.1, Φ.toHomeomorph q.2) hq
  · let : Fintype _ := hfin'.fintype
    let : Fintype _ := hfin.fintype
    exact Fintype.sum_equiv e _ _ fun q => hpt_sgn q.1.1 q.1.2 q.2

end Helpers

/-! ## Section 2 — Oriented & Fiber-Separated Regular Partner Duals -/

section OrientedSeparatedPartners

variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  (orient : SmoothOrientation4D M)
  {ι κ : Type} {belt : ι → AnnularCInfFramedSphere M ∅}
  {att : κ → AnnularCInfFramedSphere M ∅} {perm : ι ≃ κ} {p : ι → M}
  (D : Step3GeometricDualPackage_A7 belt att)
  (Col : Step3OuterCollarAvoidingDuals_A7 perm p D)

private lemma exists_uniform_fiber_ball_c7
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : Set X} (hS : IsCompact S) (y₀ : Y)
    {U : Set (X × Y)} (hU : IsOpen U) (h : ∀ x ∈ S, (x, y₀) ∈ U) :
    ∃ ρ > 0, ∀ x ∈ S, ∀ y : Y, dist y y₀ < ρ → (x, y) ∈ U := by
  have hc : IsCompact (S ×ˢ ({y₀} : Set Y)) := hS.prod isCompact_singleton
  have hsub : S ×ˢ ({y₀} : Set Y) ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; have heq : y = y₀ := Set.mem_singleton_iff.mp hy; subst heq; exact h x hx
  obtain ⟨ρ, hρ, hthick⟩ := hc.exists_thickening_subset_open hU hsub
  refine ⟨ρ, hρ, fun x hx y hy => hthick (Metric.mem_thickening_iff.mpr ⟨(x, y₀), ⟨hx, rfl⟩, ?_⟩)⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hy

omit [SecondCountableTopology M] [LocallyCompactSpace M] in
private lemma orient_separated_partner_k_c7
    (orient : SmoothOrientation4D M)
    {ι κ : Type} {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    (Ocol : Set M) (j : κ)
    (g2 : AnnularCInfFramedSphere M ∅) (ρ : ℝ) (hρ_le : ρ ≤ 1 / 4)
    (hg2_reg : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g2.framing (w, v)) ∘ annularSphereLocalFramedMap4D g2 w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hg2_att : ∀ v : ClosedD2, ‖v.1‖ < ρ → ∀ w : SphereS2, g2.framing (w, v) ∈ Set.range (att j).core ↔ w = southPoleS2)
    (hg2_bad : ∀ v : ClosedD2, ‖v.1‖ < ρ → ∀ w : SphereS2,
      g2.framing (w, v) ∉ Ocol ∪ ⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr j} : Set (ι ⊕ κ)),
        Set.range (SmoothOuterCollarSystem.sph belt att i).core)
    (hg2_inj : Set.InjOn (fun v : ClosedD2 => g2.framing (southPoleS2, v)) {v | ‖v.1‖ < ρ})
    (s_base : ℤ) (hs_base_ne : s_base ≠ 0)
    (hg2_shift : ∀ (v : Euc 2), ‖v‖ < ρ → ∀ (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
      let gv := g2.shiftFrame v r hr hb
      (∃! x : SphereS2, (att j).core x = gv.core southPoleS2) ∧
      ∀ x : SphereS2, (att j).core x = gv.core southPoleS2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att j) x)
          (annularSphereLocalCoreMap4D gv southPoleS2) (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) = s_base)
    (w_c : Euc 2) (σ : ℝ) (hσ_pos : 0 < σ) (hwc_bound : ‖w_c‖ + σ < ρ) (hwc_le1 : ‖w_c‖ + σ ≤ 1)
    (tS tF : ℤ) (htS : tS = 1 ∨ tS = -1) (htF : tF = 1 ∨ tF = -1) :
    let Osph : Set M := ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core
    let g_sep := g2.shiftFrame w_c σ hσ_pos hwc_le1
    ∃ g : AnnularCInfFramedSphere M ∅,
      Set.range g.framing = Set.range g_sep.framing ∧
      (∀ (w : SphereS2) (v : ClosedD2), w ≠ southPoleS2 → g.framing (w, v) ∉ Osph) ∧
      (∀ (v : ClosedD2), g.framing (southPoleS2, v) ∈ Set.range (att j).core ∧
        g.framing (southPoleS2, v) ∉ Ocol ∪
          ⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr j} : Set (ι ⊕ κ)),
            Set.range (SmoothOuterCollarSystem.sph belt att i).core) ∧
      Function.Injective (fun v : ClosedD2 => g.framing (southPoleS2, v)) ∧
      Set.range (fun v : ClosedD2 => g.framing (southPoleS2, v)) =
        Set.range (fun v : ClosedD2 => g_sep.framing (southPoleS2, v)) ∧
      (∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.framing (w, v)) ∘ annularSphereLocalFramedMap4D g w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let gv := g.shiftFrame v r hr hb
        (∃! x : SphereS2, (att j).core x = gv.core southPoleS2) ∧
        ∀ x : SphereS2, (att j).core x = gv.core southPoleS2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att j) x)
            (annularSphereLocalCoreMap4D gv southPoleS2) (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) = tS) ∧
      step3AnnularFrameSign orient g southPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩ = tF := by
  intro Osph g_sep
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hwc_lt : ‖w_c‖ < ρ := lt_of_le_of_lt (by linarith) hwc_bound
  have hsep_reg := g2.shiftFrame_bijective_fderiv hg2_reg w_c σ hσ_pos hwc_le1
  obtain ⟨⟨x₀, hx₀_eq, _⟩, hx₀_sgn⟩ := hg2_shift w_c hwc_lt σ hσ_pos hwc_le1
  have hsep_tr : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att j) x₀)
      (annularSphereLocalCoreMap4D g_sep southPoleS2) (sphereLocalCoord4D x₀) (sphereLocalCoord4D southPoleS2) ≠ 0 := by
    rw [hx₀_sgn x₀ hx₀_eq]; exact hs_base_ne
  let cs := orient.chartSign (chartAt Euc4 (g_sep.core southPoleS2)) (g_sep.core southPoleS2)
  have hcs_pm : cs = 1 ∨ cs = -1 := orient.chartSign_eq_pm_one _
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) _ (mem_chart_source _ _)
  let posFlag : Bool := decide (cs * tF = 1)
  obtain ⟨g, flipS, flipN, hg_def, hg_frange, _, hg_sp, hg_frame, hg_bij, hg_sgn, hg_det⟩ :=
    exists_step3_orientAlignedPartner_4d orient g_sep hsep_reg
      (annularSphereLocalCoreMap4D (att j) x₀) (sphereLocalCoord4D x₀)
      (by rw [annularSphereLocalCoreMap4D_apply_coord]; exact hx₀_eq) hsep_tr
      tS htS posFlag
  have hpt_norm (v : ClosedD2) : ‖w_c + σ • v.1‖ < ρ := by
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    calc ‖w_c + σ • v.1‖ ≤ ‖w_c‖ + ‖σ • v.1‖ := norm_add_le _ _
      _ = ‖w_c‖ + σ * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
      _ ≤ ‖w_c‖ + σ * 1 := by nlinarith
      _ < ρ := by linarith
  have hsep_avoid_Osph (w : SphereS2) (v : ClosedD2) (hw : w ≠ southPoleS2) : g_sep.framing (w, v) ∉ Osph := by
    let v' : ClosedD2 := ⟨w_c + σ • v.1, mem_closedBall_zero_iff.mpr ((hpt_norm v).le.trans (hρ_le.trans (by norm_num)))⟩
    change g2.framing (w, v') ∉ Osph
    intro hm
    rcases mem_iUnion.mp hm with ⟨i, hi⟩
    by_cases hij : i = Sum.inr j
    · subst hij; exact hw ((hg2_att v' (hpt_norm v) w).mp hi)
    · exact hg2_bad v' (hpt_norm v) w (Or.inr (mem_iUnion₂.mpr ⟨i, hij, hi⟩))
  have hsep_sp (v : ClosedD2) : g_sep.framing (southPoleS2, v) ∈ Set.range (att j).core ∧
      g_sep.framing (southPoleS2, v) ∉ Ocol ∪
        ⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr j} : Set (ι ⊕ κ)),
          Set.range (SmoothOuterCollarSystem.sph belt att i).core := by
    let v' : ClosedD2 := ⟨w_c + σ • v.1, mem_closedBall_zero_iff.mpr ((hpt_norm v).le.trans (hρ_le.trans (by norm_num)))⟩
    exact ⟨(hg2_att v' (hpt_norm v) southPoleS2).mpr rfl, hg2_bad v' (hpt_norm v) southPoleS2⟩
  have hsep_inj : Function.Injective (fun v : ClosedD2 => g_sep.framing (southPoleS2, v)) := by
    intro a b hab
    let va : ClosedD2 := ⟨w_c + σ • a.1, mem_closedBall_zero_iff.mpr ((hpt_norm a).le.trans (hρ_le.trans (by norm_num)))⟩
    let vb : ClosedD2 := ⟨w_c + σ • b.1, mem_closedBall_zero_iff.mpr ((hpt_norm b).le.trans (hρ_le.trans (by norm_num)))⟩
    have hva : g_sep.framing (southPoleS2, a) = g2.framing (southPoleS2, va) := rfl
    have hvb : g_sep.framing (southPoleS2, b) = g2.framing (southPoleS2, vb) := rfl
    have heq : va = vb := hg2_inj (show va ∈ {v : ClosedD2 | ‖v.1‖ < ρ} from hpt_norm a)
      (show vb ∈ {v : ClosedD2 | ‖v.1‖ < ρ} from hpt_norm b) (hva.symm.trans (hab.trans hvb))
    have h1 : w_c + σ • a.1 = w_c + σ • b.1 := congrArg Subtype.val heq
    exact Subtype.ext ((smul_right_injective (Euc 2) hσ_pos.ne') (add_left_cancel h1))
  have hfsign : step3AnnularFrameSign orient g southPoleS2 z₀ = tF := by
    rw [step3AnnularFrameSign_eq_det orient g southPoleS2 z₀ (hg_bij southPoleS2 z₀)]
    have hfr0 : g.framing (southPoleS2, z₀) = g_sep.core southPoleS2 := hg_sp
    rw [hfr0]
    change cs * (if 0 < step3FrameDet g southPoleS2 z₀ then 1 else -1) = tF
    rcases hcs_pm with hcs | hcs <;> rcases htF with htf | htf
    · rw [hcs, htf]; have hd : 0 < step3FrameDet g southPoleS2 z₀ := hg_det.mpr (by simp [posFlag, hcs, htf]); simp [hd]
    · rw [hcs, htf]; have hd : ¬ 0 < step3FrameDet g southPoleS2 z₀ := fun h => by
        have := hg_det.mp h; simp [posFlag, hcs, htf] at this
      simp [hd]
    · rw [hcs, htf]; have hd : ¬ 0 < step3FrameDet g southPoleS2 z₀ := fun h => by
        have := hg_det.mp h; simp [posFlag, hcs, htf] at this
      simp [hd]
    · rw [hcs, htf]; have hd : 0 < step3FrameDet g southPoleS2 z₀ := hg_det.mpr (by simp [posFlag, hcs, htf]); simp [hd]
  have hshift_g : ∀ (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
      let gv := g.shiftFrame v r hr hb
      (∃! x : SphereS2, (att j).core x = gv.core southPoleS2) ∧
      ∀ x : SphereS2, (att j).core x = gv.core southPoleS2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att j) x)
          (annularSphereLocalCoreMap4D gv southPoleS2) (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) = tS := by
    intro v r hr hb
    let v_eff : Euc 2 := if flipN then reflectV0Euc2CLE v else v
    have hv_eff_norm : ‖v_eff‖ = ‖v‖ := by
      dsimp only [v_eff]; split_ifs
      · exact reflectV0Euc2CLE_norm v
      · rfl
    let v_tot : Euc 2 := w_c + σ • v_eff
    let r_tot : ℝ := σ * r
    have hr_tot : 0 < r_tot := mul_pos hσ_pos hr
    have hv_tot_lt : ‖v_tot‖ < ρ := by
      have hv1 : ‖v_eff‖ ≤ 1 := by rw [hv_eff_norm]; linarith
      calc ‖v_tot‖ ≤ ‖w_c‖ + ‖σ • v_eff‖ := norm_add_le _ _
        _ = ‖w_c‖ + σ * ‖v_eff‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
        _ ≤ ‖w_c‖ + σ * 1 := by nlinarith
        _ < ρ := by linarith
    have htot_le1 : ‖v_tot‖ + r_tot ≤ 1 := by
      have h1 : ‖v_tot‖ + r_tot ≤ ‖w_c‖ + σ * (‖v_eff‖ + r) := by
        have htri : ‖w_c + σ • v_eff‖ ≤ ‖w_c‖ + σ * ‖v_eff‖ := by
          calc ‖w_c + σ • v_eff‖ ≤ ‖w_c‖ + ‖σ • v_eff‖ := norm_add_le _ _
            _ = ‖w_c‖ + σ * ‖v_eff‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
        dsimp only [v_tot, r_tot]; linarith
      have h2 : ‖v_eff‖ + r ≤ 1 := by rw [hv_eff_norm]; exact hb
      have h3 : ‖w_c‖ + σ * (‖v_eff‖ + r) ≤ ‖w_c‖ + σ := by nlinarith
      linarith
    let g2_sh := g2.shiftFrame v_tot r_tot hr_tot htot_le1
    obtain ⟨huniq2, hsgn2⟩ := hg2_shift v_tot hv_tot_lt r_tot hr_tot htot_le1
    have hcore_eq : (g.shiftFrame v r hr hb).core southPoleS2 = g2_sh.core southPoleS2 := by
      change g.framing (southPoleS2, ⟨v + r • 0, _⟩) = g2.framing (southPoleS2, ⟨v_tot + r_tot • 0, _⟩)
      rw [hg_frame]
      have hsp_fl : (if flipS = true then reflectX0SphereS2 southPoleS2 else southPoleS2) = southPoleS2 := by
        split_ifs <;> simp [step3_reflectX0_south]
      rw [hsp_fl]
      refine congrArg (fun u => g2.framing (southPoleS2, u)) (Subtype.ext ?_)
      change w_c + σ • (if flipN = true then reflectV0ClosedD2 ⟨v + r • 0, _⟩ else ⟨v + r • 0, _⟩).1 = v_tot + r_tot • 0
      dsimp only [v_tot, v_eff]
      cases flipN <;> simp [reflectV0ClosedD2, reflectV0Euc2CLE]
    have hloc_eq : annularSphereLocalCoreMap4D (g.shiftFrame v r hr hb) southPoleS2 =
        annularSphereLocalCoreMap4D (if flipS then g2_sh.reverseOrient else g2_sh) southPoleS2 := by
      funext u
      simp only [annularSphereLocalCoreMap4D, annularLocalCoreMap4D, AnnularCInfFramedSphere.shiftFrame, hg_def]
      cases flipN <;> cases flipS <;>
        simp only [Bool.false_eq_true, ↓reduceIte, AnnularCInfFramedSphere.reflectNormal_extMap,
          AnnularCInfFramedSphere.reverseOrient, AnnularCInfFramedSphere.shiftFrame, g_sep, g2_sh, v_tot, v_eff,
          smul_zero, add_zero]
    have hts_rel : (if flipS then -s_base else s_base) = tS := by
      have h0 := hg_sgn
      rw [hg_def] at h0
      have h1 : annularSphereLocalCoreMap4D (if flipN = true then (if flipS = true then g_sep.reverseOrient else g_sep).reflectNormal
          else if flipS = true then g_sep.reverseOrient else g_sep) southPoleS2 =
          annularSphereLocalCoreMap4D (if flipS = true then g_sep.reverseOrient else g_sep) southPoleS2 := by
        cases flipN <;> simp [AnnularCInfFramedSphere.reflectNormal_coreMap]
      rw [h1] at h0
      cases flipS
      · simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        rw [hx₀_sgn x₀ hx₀_eq] at h0; exact h0
      · simp only [↓reduceIte] at h0 ⊢
        rw [manifoldTransverseSign4D_annular_reverseOrient_right orient g_sep southPoleS2
          (by rw [g_sep.reverseOrient_core, step3_reflectX0_south, annularSphereLocalCoreMap4D_apply_coord]; exact hx₀_eq),
          step3_reflectX0_south, hx₀_sgn x₀ hx₀_eq] at h0
        exact h0
    refine ⟨by simpa only [hcore_eq] using huniq2, fun x hx => ?_⟩
    rw [hloc_eq]
    cases flipS
    · simp only [Bool.false_eq_true, ↓reduceIte] at hts_rel ⊢
      exact (hsgn2 x (hx.trans hcore_eq)).trans hts_rel
    · simp only [↓reduceIte] at hts_rel ⊢
      rw [manifoldTransverseSign4D_annular_reverseOrient_right orient g2_sh southPoleS2
        (by rw [g2_sh.reverseOrient_core, step3_reflectX0_south, annularSphereLocalCoreMap4D_apply_coord]
            exact hx.trans hcore_eq), step3_reflectX0_south, hsgn2 x (hx.trans hcore_eq)]
      exact hts_rel
  refine ⟨g, hg_frange, ?_, ?_, ?_, ?_, hg_bij, hshift_g, hfsign⟩
  · intro w v hw
    rw [hg_frame]
    apply hsep_avoid_Osph
    split_ifs with hf
    · intro h; exact hw (reflectX0SphereS2.injective (h.trans step3_reflectX0_south.symm))
    · exact hw
  · intro v
    rw [hg_frame]
    have hsp_fl : (if flipS = true then reflectX0SphereS2 southPoleS2 else southPoleS2) = southPoleS2 := by
      split_ifs <;> simp [step3_reflectX0_south]
    rw [hsp_fl]; exact hsep_sp _
  · intro a b hab
    dsimp only at hab
    rw [hg_frame, hg_frame] at hab
    have hsp_fl : (if flipS = true then reflectX0SphereS2 southPoleS2 else southPoleS2) = southPoleS2 := by
      split_ifs <;> simp [step3_reflectX0_south]
    rw [hsp_fl] at hab
    have h1 := hsep_inj hab
    split_ifs at h1 with hf
    · exact reflectV0ClosedD2.injective h1
    · exact h1
  · ext m; constructor
    · rintro ⟨v, rfl⟩
      dsimp only
      rw [hg_frame]
      have hsp_fl : (if flipS = true then reflectX0SphereS2 southPoleS2 else southPoleS2) = southPoleS2 := by
        split_ifs <;> simp [step3_reflectX0_south]
      rw [hsp_fl]; exact ⟨_, rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨if flipN then reflectV0ClosedD2.symm v else v, ?_⟩
      dsimp only
      rw [hg_frame]
      have hsp_fl : (if flipS = true then reflectX0SphereS2 southPoleS2 else southPoleS2) = southPoleS2 := by
        split_ifs <;> simp [step3_reflectX0_south]
      rw [hsp_fl]
      cases flipN <;> simp [reflectV0ClosedD2.apply_symm_apply]

omit [LocallyCompactSpace M] in
/-- Align every attaching-sphere geometric dual to `southPoleS2`, straighten offset pole hits,
separate the finite incidence fibers `{k | Col.pairY k = j}` into pairwise disjoint normal-fiber
sub-disks, and independently prescribe both transverse crossing sign and intrinsic 4D framing sign. -/
theorem exists_step3_orientedSeparatedPartners_c7
    (hreg : ∀ (j : κ) (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D.dual (Sum.inr j)).framing (w, v)) ∘
        annularSphereLocalFramedMap4D (D.dual (Sum.inr j)) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hatt_inj : ∀ j : κ, Function.Injective (att j).core)
    (targetSign targetFrameSign : Col.χ → ℤ)
    (htS : ∀ k, targetSign k = 1 ∨ targetSign k = -1)
    (htF : ∀ k, targetFrameSign k = 1 ∨ targetFrameSign k = -1) :
    let Ocol : Set M := ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen)
    let Osph : Set M := ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core
    ∃ g : Col.χ → AnnularCInfFramedSphere M ∅,
      (∀ k, Set.range (g k).framing ⊆ Set.range (D.dual (Sum.inr (Col.pairY k))).framing) ∧
      LocallyFinite (fun k => Set.range (g k).framing) ∧
      (∀ k, Set.range (g k).framing ⊆ Ocolᶜ) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), w ≠ southPoleS2 → (g k).framing (w, v) ∉ Osph) ∧
      (∀ k (v : ClosedD2), (g k).framing (southPoleS2, v) ∈ Set.range (att (Col.pairY k)).core ∧
        (g k).framing (southPoleS2, v) ∉ Ocol ∪
          ⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr (Col.pairY k)} : Set (ι ⊕ κ)),
            Set.range (SmoothOuterCollarSystem.sph belt att i).core) ∧
      (∀ k, Function.Injective (fun v : ClosedD2 => (g k).framing (southPoleS2, v))) ∧
      Pairwise (Disjoint on fun k => Set.range (fun v : ClosedD2 => (g k).framing (southPoleS2, v))) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((g k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (g k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ k (v : Euc 2) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let gv := (g k).shiftFrame v r hr hb
        (∃! x : SphereS2, (att (Col.pairY k)).core x = gv.core southPoleS2) ∧
        ∀ x : SphereS2, (att (Col.pairY k)).core x = gv.core southPoleS2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (Col.pairY k)) x)
            (annularSphereLocalCoreMap4D gv southPoleS2) (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) =
            targetSign k) ∧
      (∀ k, step3AnnularFrameSign orient (g k) southPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩ =
        targetFrameSign k) := by
  intro Ocol Osph
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hOcol_cl : IsClosed Ocol := Col.C.φ_lf.closure.isClosed_iUnion fun _ => isClosed_closure
  have hsf_lf : LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph belt att i).core) :=
    D.sph_framing_lf.subset fun i => (SmoothOuterCollarSystem.sph belt att i).range_core_subset
  -- Step 1: Per attaching sphere `j : κ`, build an offset-aligned regular dual `g2 j` with pole-hit radius `ρ j`.
  have hper_j : ∀ j : κ, ∃ (g2 : AnnularCInfFramedSphere M ∅) (ρ : ℝ),
      0 < ρ ∧ ρ ≤ 1 / 4 ∧
      Set.range g2.framing ⊆ Set.range (D.dual (Sum.inr j)).framing ∧
      Set.range g2.framing ⊆ Ocolᶜ ∧
      (∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g2.framing (w, v)) ∘ annularSphereLocalFramedMap4D g2 w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ v : ClosedD2, ‖v.1‖ < ρ → ∀ w : SphereS2, g2.framing (w, v) ∈ Set.range (att j).core ↔ w = southPoleS2) ∧
      (∀ v : ClosedD2, ‖v.1‖ < ρ → ∀ w : SphereS2,
        g2.framing (w, v) ∉ Ocol ∪ ⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr j} : Set (ι ⊕ κ)),
          Set.range (SmoothOuterCollarSystem.sph belt att i).core) ∧
      Set.InjOn (fun v : ClosedD2 => g2.framing (southPoleS2, v)) {v | ‖v.1‖ < ρ} ∧
      ∃ s_base : ℤ, s_base ≠ 0 ∧
        ∀ (v : Euc 2), ‖v‖ < ρ → ∀ (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
          let gv := g2.shiftFrame v r hr hb
          (∃! x : SphereS2, (att j).core x = gv.core southPoleS2) ∧
          ∀ x : SphereS2, (att j).core x = gv.core southPoleS2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att j) x)
              (annularSphereLocalCoreMap4D gv southPoleS2) (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) = s_base := by
    intro j
    obtain ⟨Φ, hΦ⟩ := exists_so3ToSouthPoleDiffeo (D.pole (Sum.inr j))
    let g₀ := (D.dual (Sum.inr j)).reparamS2 Φ
    have hg₀_reg := (D.dual (Sum.inr j)).reparamS2_bijective_fderiv Φ (hreg j)
    have hg₀_hit : (att j).core (D.s_dual (Sum.inr j)) = g₀.core southPoleS2 := by
      rw [AnnularCInfFramedSphere.reparamS2_core, hΦ]; exact D.hit (Sum.inr j)
    have hg₀_tr_raw : manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)))
        (annularSphereLocalCoreMap4D (D.dual (Sum.inr j)) (D.pole (Sum.inr j)))
        (sphereLocalCoord4D (D.s_dual (Sum.inr j))) (sphereLocalCoord4D (D.pole (Sum.inr j))) ≠ 0 :=
      manifoldTransverseSign4D_ne_zero_of_stereo_A7_c7 orient (att j) (D.dual (Sum.inr j))
        (D.s_dual (Sum.inr j)) (D.pole (Sum.inr j)) (D.hit (Sum.inr j)) (D.transverse (Sum.inr j))
    have hg₀_tr : manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)))
        (annularSphereLocalCoreMap4D g₀ southPoleS2)
        (sphereLocalCoord4D (D.s_dual (Sum.inr j))) (sphereLocalCoord4D southPoleS2) ≠ 0 := by
      have hEq : annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)) (sphereLocalCoord4D (D.s_dual (Sum.inr j))) =
          (D.dual (Sum.inr j)).core (Φ.toHomeomorph southPoleS2) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, hΦ]; exact D.hit (Sum.inr j)
      rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ (D.dual (Sum.inr j)) Φ _ southPoleS2 hEq, hΦ]
      exact hg₀_tr_raw
    have hg₀_col : ∀ w : SphereS2, g₀.core w ∉ Ocol := by
      intro w hw
      rcases mem_iUnion.mp hw with ⟨l, hl⟩
      exact Set.disjoint_left.mp (Col.coll_disj_dual l (Sum.inr j)) hl ⟨Φ.toHomeomorph w, rfl⟩
    obtain ⟨r₁, hr₁, hr₁_spec⟩ := exists_uniform_fiber_ball_c7
      (isCompact_univ : IsCompact (univ : Set SphereS2)) z₀
      (hOcol_cl.isOpen_compl.preimage g₀.framing.continuous) (fun w _ => hg₀_col w)
    let a := min (1 / 2 : ℝ) (r₁ / 2)
    have ha_pos : 0 < a := lt_min (by norm_num) (half_pos hr₁)
    have ha_le1 : ‖(0 : Euc 2)‖ + a ≤ 1 := by rw [norm_zero, zero_add]; linarith [min_le_left (1 / 2 : ℝ) (r₁ / 2)]
    let g₁ := g₀.shiftFrame 0 a ha_pos ha_le1
    have hg₁_core : g₁.core = g₀.core := by
      ext w; change g₀.framing (w, ⟨0 + a • 0, _⟩) = g₀.framing (w, ⟨0, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
    have hg₁_loc : annularSphereLocalCoreMap4D g₁ southPoleS2 = annularSphereLocalCoreMap4D g₀ southPoleS2 := by
      funext u; change g₀.extMap (sphereLocalParam4D southPoleS2 u, 0 + a • 0) = _; simp [annularSphereLocalCoreMap4D, annularLocalCoreMap4D]
    have hg₁_Ocol : Set.range g₁.framing ⊆ Ocolᶜ := by
      rintro _ ⟨⟨w, v⟩, rfl⟩
      apply hr₁_spec w (mem_univ w) ⟨0 + a • v.1, _⟩
      rw [Subtype.dist_eq, dist_eq_norm]
      change ‖(0 + a • v.1) - 0‖ < r₁
      rw [zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
      have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have ha2 : a ≤ r₁ / 2 := min_le_right _ _
      nlinarith
    have hg₁_reg := g₀.shiftFrame_bijective_fderiv hg₀_reg 0 a ha_pos ha_le1
    obtain ⟨_, g₂, _, _, hg₂_core, hg₂_loc, hg₂_sub, hg₂_reg, hg₂_fixed, _⟩ :=
      exists_step3_offsetAlignedPartner_4d orient (att j) g₁ hg₁_reg (D.s_dual (Sum.inr j))
        (by rw [hg₁_core]; exact hg₀_hit) (by rw [hg₁_loc]; exact hg₀_tr)
    have hg₂_core_eq : g₂.core = g₀.core := hg₂_core.trans hg₁_core
    have hg₂_unique : ∀ w : SphereS2, g₂.core w ∈ Set.range (att j).core → w = southPoleS2 := by
      intro w hw
      rw [hg₂_core_eq] at hw
      apply Φ.toHomeomorph.injective
      rw [hΦ]
      exact D.unique_hit_sph (Sum.inr j) (Φ.toHomeomorph w) (mem_iUnion.mpr ⟨Sum.inr j, hw⟩)
    let Bad_j : Set M := Ocol ∪ ⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr j} : Set (ι ⊕ κ)),
      Set.range (SmoothOuterCollarSystem.sph belt att i).core
    have hBad_cl : IsClosed Bad_j := by
      refine hOcol_cl.union ?_
      have hlf_sub : LocallyFinite (fun i : ι ⊕ κ => if i ≠ Sum.inr j then Set.range (SmoothOuterCollarSystem.sph belt att i).core else ∅) :=
        hsf_lf.subset fun i => by split_ifs <;> simp
      have heq : (⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr j} : Set (ι ⊕ κ)),
          Set.range (SmoothOuterCollarSystem.sph belt att i).core) =
          ⋃ i : ι ⊕ κ, if i ≠ Sum.inr j then Set.range (SmoothOuterCollarSystem.sph belt att i).core else ∅ := by
        ext m; simp
      rw [heq]
      exact hlf_sub.isClosed_iUnion fun i => by
        split_ifs
        · exact (isCompact_range (SmoothOuterCollarSystem.sph belt att i).core.continuous).isClosed
        · exact isClosed_empty
    have hBad_disj : Disjoint (Set.range g₂.core) Bad_j := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨w, rfl⟩ (hOc | hOth)
      · exact hg₀_col w (hg₂_core_eq ▸ hOc)
      · rcases mem_iUnion₂.mp hOth with ⟨i, hi, hmi⟩
        have hws : w = southPoleS2 := by
          apply Φ.toHomeomorph.injective
          rw [hΦ]
          have hmi' : (D.dual (Sum.inr j)).core (Φ.toHomeomorph w) ∈ Set.range (SmoothOuterCollarSystem.sph belt att i).core := by
            change g₀.core w ∈ _; rw [← hg₂_core_eq]; exact hmi
          exact D.unique_hit_sph (Sum.inr j) (Φ.toHomeomorph w) (mem_iUnion.mpr ⟨i, hmi'⟩)
        subst hws
        have hm' : (att j).core (D.s_dual (Sum.inr j)) ∈
            ⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr j} : Set (ι ⊕ κ)),
              Set.range (SmoothOuterCollarSystem.sph belt att i).core := by
          rw [hg₀_hit, ← hg₂_core_eq]; exact mem_iUnion₂.mpr ⟨i, hi, hmi⟩
        exact D.hit_out_sph (Sum.inr j) hm'
    have hg₂_tr : manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)))
        (annularSphereLocalCoreMap4D g₂ southPoleS2)
        (sphereLocalCoord4D (D.s_dual (Sum.inr j))) (sphereLocalCoord4D southPoleS2) ≠ 0 := by
      rw [hg₂_loc southPoleS2, hg₁_loc]; exact hg₀_tr
    obtain ⟨ρ, hρ_pos, hρ_le, hρ_att, hρ_bad, hρ_inj, hρ_shift⟩ :=
      exists_step3_alignedPartner_poleHits_4d orient (att j) g₂ (hatt_inj j)
        (D.s_dual (Sum.inr j)) (by rw [hg₂_core_eq]; exact hg₀_hit)
        hg₂_unique hg₂_fixed hg₂_tr hBad_cl hBad_disj
    have hg₂_sub_D : Set.range g₂.framing ⊆ Set.range (D.dual (Sum.inr j)).framing :=
      hg₂_sub.trans ((g₀.shiftFrame_range_subset 0 a ha_pos ha_le1).trans
        (by rw [AnnularCInfFramedSphere.reparamS2_range_framing]))
    exact ⟨g₂, ρ, hρ_pos, hρ_le, hg₂_sub_D, hg₂_sub.trans hg₁_Ocol, hg₂_reg,
      hρ_att, hρ_bad, hρ_inj, _, hg₂_tr, hρ_shift⟩
  choose g2 ρ hρ_pos hρ_le hg2_sub hg2_Ocol hg2_reg hg2_att hg2_bad hg2_inj s_base hs_base_ne hg2_shift using hper_j
  -- Step 2: Separate each finite fiber `{k | Col.pairY k = j}` inside `ball 0 (ρ j)` and orient each copy!
  let hfin_fib (j : κ) : {k : Col.χ | Col.pairY k = j}.Finite :=
    Step3OuterCollarAvoidingDuals_A7.att_incidence_finite D Col j
  let fiberEquiv (j : κ) : {k : Col.χ // Col.pairY k = j} ≃ Fin ((hfin_fib j).toFinset.card) :=
    (Equiv.subtypeEquivRight (fun k => (Set.Finite.mem_toFinset (hfin_fib j)).symm)).trans
      (Finset.equivFin _)
  let N_fib (j : κ) : ℕ := (hfin_fib j).toFinset.card
  let idx_k (k : Col.χ) : Fin (N_fib (Col.pairY k)) := fiberEquiv (Col.pairY k) ⟨k, rfl⟩
  let step_fib (j : κ) : ℝ := ρ j / (2 * ((N_fib j : ℝ) + 1))
  let σ_fib (j : κ) : ℝ := ρ j / (6 * ((N_fib j : ℝ) + 1))
  let w_k (k : Col.χ) : Euc 2 := WithLp.toLp 2 ![(((idx_k k).1 : ℝ) + 1) * step_fib (Col.pairY k), 0]
  have hσ_pos (j : κ) : 0 < σ_fib j := div_pos (hρ_pos j) (by positivity)
  have hstep_pos (j : κ) : 0 < step_fib j := div_pos (hρ_pos j) (by positivity)
  have hwk_norm (k : Col.χ) : ‖w_k k‖ = (((idx_k k).1 : ℝ) + 1) * step_fib (Col.pairY k) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hnn : 0 ≤ (((idx_k k).1 : ℝ) + 1) * step_fib (Col.pairY k) :=
      mul_nonneg (by positivity) (hstep_pos (Col.pairY k)).le
    have hsq : ‖w_k k 0‖ ^ 2 + ‖w_k k 1‖ ^ 2 = ((((idx_k k).1 : ℝ) + 1) * step_fib (Col.pairY k)) ^ 2 := by
      simp [w_k, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsq, Real.sqrt_sq hnn]
  have hwk_bound (k : Col.χ) : ‖w_k k‖ + σ_fib (Col.pairY k) < ρ (Col.pairY k) := by
    rw [hwk_norm k]
    have hi : ((idx_k k).1 : ℝ) + 1 ≤ (N_fib (Col.pairY k) : ℝ) := by exact_mod_cast (idx_k k).2
    have hden : 0 < (N_fib (Col.pairY k) : ℝ) + 1 := by positivity
    dsimp only [step_fib, σ_fib]
    have h1 : (((idx_k k).1 : ℝ) + 1) * (ρ (Col.pairY k) / (2 * ((N_fib (Col.pairY k) : ℝ) + 1))) ≤
        (N_fib (Col.pairY k) : ℝ) * (ρ (Col.pairY k) / (2 * ((N_fib (Col.pairY k) : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right hi (div_nonneg (hρ_pos _).le (by positivity))
    have h2 : (N_fib (Col.pairY k) : ℝ) * (ρ (Col.pairY k) / (2 * ((N_fib (Col.pairY k) : ℝ) + 1))) +
        ρ (Col.pairY k) / (6 * ((N_fib (Col.pairY k) : ℝ) + 1)) < ρ (Col.pairY k) := by
      have heq : (N_fib (Col.pairY k) : ℝ) * (ρ (Col.pairY k) / (2 * ((N_fib (Col.pairY k) : ℝ) + 1))) +
          ρ (Col.pairY k) / (6 * ((N_fib (Col.pairY k) : ℝ) + 1)) =
          ρ (Col.pairY k) * (3 * (N_fib (Col.pairY k) : ℝ) + 1) / (6 * ((N_fib (Col.pairY k) : ℝ) + 1)) := by
        field_simp [hden.ne']; ring
      rw [heq, div_lt_iff₀ (by positivity : 0 < 6 * ((N_fib (Col.pairY k) : ℝ) + 1))]
      nlinarith [hρ_pos (Col.pairY k)]
    linarith
  have hwk_le1 (k : Col.χ) : ‖w_k k‖ + σ_fib (Col.pairY k) ≤ 1 :=
    (hwk_bound k).le.trans ((hρ_le (Col.pairY k)).trans (by norm_num))
  let g_sep (k : Col.χ) : AnnularCInfFramedSphere M ∅ :=
    (g2 (Col.pairY k)).shiftFrame (w_k k) (σ_fib (Col.pairY k)) (hσ_pos _) (hwk_le1 k)
  -- Orient each `g_sep k` via `orient_separated_partner_k_c7`
  have h_orient_k := fun k : Col.χ =>
    orient_separated_partner_k_c7 orient Ocol (Col.pairY k) (g2 (Col.pairY k)) (ρ (Col.pairY k))
      (hρ_le (Col.pairY k)) (hg2_reg (Col.pairY k)) (hg2_att (Col.pairY k)) (hg2_bad (Col.pairY k))
      (hg2_inj (Col.pairY k)) (s_base (Col.pairY k)) (hs_base_ne (Col.pairY k)) (hg2_shift (Col.pairY k))
      (w_k k) (σ_fib (Col.pairY k)) (hσ_pos (Col.pairY k)) (hwk_bound k) (hwk_le1 k)
      (targetSign k) (targetFrameSign k) (htS k) (htF k)
  choose g hg_frange hg_avoid_Osph hg_sp hg_inj hg_sp_range hg_bij hg_shift hg_fsign using h_orient_k
  -- Step 3: Verify global range inclusion, local finiteness, `Ocolᶜ`, and pairwise disjoint pole disks!
  have hg_sub_D (k : Col.χ) : Set.range (g k).framing ⊆ Set.range (D.dual (Sum.inr (Col.pairY k))).framing := by
    rw [hg_frange k]
    exact ((g2 (Col.pairY k)).shiftFrame_range_subset _ _ _ _).trans (hg2_sub (Col.pairY k))
  have hg_Ocol (k : Col.χ) : Set.range (g k).framing ⊆ Ocolᶜ := by
    rw [hg_frange k]
    exact ((g2 (Col.pairY k)).shiftFrame_range_subset _ _ _ _).trans (hg2_Ocol (Col.pairY k))
  have hg_lf : LocallyFinite (fun k => Set.range (g k).framing) := by
    intro x
    obtain ⟨U, hU, hfin⟩ := D.dual_framing_lf x
    have hfinκ : {j : κ | (Set.range (D.dual (Sum.inr j)).framing ∩ U).Nonempty}.Finite :=
      hfin.preimage (f := Sum.inr) Sum.inr_injective.injOn
    refine ⟨U, hU, (hfinκ.biUnion fun j _ => hfin_fib j).subset ?_⟩
    rintro k ⟨y, hy, hyU⟩
    exact mem_iUnion₂.mpr ⟨Col.pairY k, ⟨y, hg_sub_D k hy, hyU⟩, rfl⟩
  have hg_pw_sp : Pairwise (Disjoint on fun k => Set.range (fun v : ClosedD2 => (g k).framing (southPoleS2, v))) := by
    intro k₁ k₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro m hm₁ hm₂
    dsimp only at hm₁ hm₂
    by_cases hY : Col.pairY k₁ = Col.pairY k₂
    · rw [hg_sp_range k₁] at hm₁; rw [hg_sp_range k₂] at hm₂
      rcases hm₁ with ⟨v₁, rfl⟩; rcases hm₂ with ⟨v₂, heq⟩
      let j := Col.pairY k₁
      have hY' : Col.pairY k₂ = j := hY.symm
      have hnorm1 : ‖w_k k₁ + σ_fib j • v₁.1‖ < ρ j := by
        have hv : ‖v₁.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₁.2
        calc ‖w_k k₁ + σ_fib j • v₁.1‖ ≤ ‖w_k k₁‖ + ‖σ_fib j • v₁.1‖ := norm_add_le _ _
          _ = ‖w_k k₁‖ + σ_fib j * ‖v₁.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hσ_pos j)]
          _ ≤ ‖w_k k₁‖ + σ_fib j * 1 := by nlinarith [hσ_pos j]
          _ < ρ j := by linarith [hwk_bound k₁]
      have hnorm2 : ‖w_k k₂ + σ_fib j • v₂.1‖ < ρ j := by
        have hv : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
        calc ‖w_k k₂ + σ_fib j • v₂.1‖ ≤ ‖w_k k₂‖ + ‖σ_fib j • v₂.1‖ := norm_add_le _ _
          _ = ‖w_k k₂‖ + σ_fib j * ‖v₂.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hσ_pos j)]
          _ ≤ ‖w_k k₂‖ + σ_fib j * 1 := by nlinarith [hσ_pos j]
          _ < ρ j := by rw [← hY']; linarith [hwk_bound k₂]
      let va : ClosedD2 := ⟨w_k k₁ + σ_fib j • v₁.1, mem_closedBall_zero_iff.mpr
        (hnorm1.le.trans ((hρ_le j).trans (by norm_num)))⟩
      let vb : ClosedD2 := ⟨w_k k₂ + σ_fib j • v₂.1, mem_closedBall_zero_iff.mpr
        (hnorm2.le.trans ((hρ_le j).trans (by norm_num)))⟩
      have hsame : (g2 j).framing (southPoleS2, va) = (g2 j).framing (southPoleS2, vb) := by
        have heq' : (g2 (Col.pairY k₂)).framing (southPoleS2, ⟨w_k k₂ + σ_fib (Col.pairY k₂) • v₂.1, _⟩) =
            (g2 j).framing (southPoleS2, va) := heq
        have hsubst : ∀ (j' : κ) (hj' : j' = j) (x : ClosedD2),
            (g2 j').framing (southPoleS2, x) = (g2 j).framing (southPoleS2, x) := by
          rintro _ rfl _; rfl
        rw [hsubst (Col.pairY k₂) hY' _] at heq'
        have hx : (⟨w_k k₂ + σ_fib (Col.pairY k₂) • v₂.1, by
            rw [hY']; exact vb.2⟩ : ClosedD2) = vb :=
          Subtype.ext (by change w_k k₂ + σ_fib (Col.pairY k₂) • v₂.1 = w_k k₂ + σ_fib j • v₂.1; rw [hY'])
        exact heq'.symm.trans (by congr 1; exact Prod.ext rfl hx)
      have hva_mem : va ∈ {v : ClosedD2 | ‖v.1‖ < ρ j} := hnorm1
      have hvb_mem : vb ∈ {v : ClosedD2 | ‖v.1‖ < ρ j} := hnorm2
      have hv_eq : w_k k₁ + σ_fib j • v₁.1 = w_k k₂ + σ_fib j • v₂.1 :=
        congrArg Subtype.val (hg2_inj j hva_mem hvb_mem hsame)
      have hidx_ne : (idx_k k₁).1 ≠ (idx_k k₂).1 := by
        intro hnum
        have h1 : fiberEquiv j ⟨k₁, rfl⟩ = fiberEquiv j ⟨k₂, hY'⟩ := by
          apply Fin.ext
          change (idx_k k₁).1 = (fiberEquiv j ⟨k₂, hY'⟩).1
          have hsub_eq : ∀ (j' : κ) (hj' : Col.pairY k₂ = j'),
              (fiberEquiv j' ⟨k₂, hj'⟩).1 = (idx_k k₂).1 := by
            intro j' hj'; subst hj'; rfl
          rw [hsub_eq j hY']; exact hnum
        have h2 := congrArg Subtype.val ((fiberEquiv j).injective h1)
        exact hne h2
      have hcoord0 := congrArg (fun u : Euc 2 => u 0) hv_eq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w_k,
        Matrix.cons_val_zero] at hcoord0
      have hstep_eq : step_fib (Col.pairY k₂) = step_fib j := congrArg step_fib hY'
      rw [hstep_eq] at hcoord0
      have hv1_abs : |v₁.1 0| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v₁.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v₁.2)
      have hv2_abs : |v₂.1 0| ≤ 1 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v₂.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v₂.2)
      have hdiff_ge : (1 : ℝ) ≤ |((idx_k k₁).1 : ℝ) - ((idx_k k₂).1 : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt
        · have : ((idx_k k₁).1 : ℝ) + 1 ≤ ((idx_k k₂).1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((idx_k k₂).1 : ℝ) + 1 ≤ ((idx_k k₁).1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hrel : step_fib j = 3 * σ_fib j := by
        dsimp only [step_fib, σ_fib]
        have hden : ((N_fib j : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hden]; ring
      have hdiff_eq : (((idx_k k₁).1 : ℝ) - ((idx_k k₂).1 : ℝ)) * step_fib j = σ_fib j * (v₂.1 0 - v₁.1 0) := by
        linarith
      have habs_eq := congrArg abs hdiff_eq
      rw [abs_mul, abs_mul, abs_of_pos (hstep_pos j), abs_of_pos (hσ_pos j), hrel] at habs_eq
      have hbd1 : 3 * σ_fib j ≤ |((idx_k k₁).1 : ℝ) - ((idx_k k₂).1 : ℝ)| * (3 * σ_fib j) := by
        nlinarith [hσ_pos j]
      have hbd2 : |v₂.1 0 - v₁.1 0| ≤ 2 := by
        calc |v₂.1 0 - v₁.1 0| ≤ |v₂.1 0| + |v₁.1 0| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add hv2_abs hv1_abs
          _ = 2 := by norm_num
      nlinarith [hσ_pos j]
    · rcases hm₁ with ⟨v₁, rfl⟩; rcases hm₂ with ⟨v₂, heq⟩
      dsimp only at heq
      have h1 := (hg_sp k₁ v₁).1
      have h2 := (hg_sp k₂ v₂).2
      rw [heq] at h2
      exact h2 (Or.inr (mem_iUnion₂.mpr ⟨Sum.inr (Col.pairY k₁), fun h => hY (Sum.inr.inj h), h1⟩))
  exact ⟨g, hg_sub_D, hg_lf, hg_Ocol, hg_avoid_Osph, hg_sp, hg_inj, hg_pw_sp, hg_bij, hg_shift, hg_fsign⟩

end OrientedSeparatedPartners

/-! ## Section 3 — Countable Induction Generic Transversal Partner Family -/

section GenericPartnerFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Complete generic transversal partner family ready for smooth double-tube neck assembly. -/
structure Step3GenericPartnerFamily5D
    (orient : SmoothOrientation4D M)
    {ι κ : Type} {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅} {perm : ι ≃ κ} {p : ι → M}
    (D : Step3GeometricDualPackage_A7 belt att)
    (Col : Step3OuterCollarAvoidingDuals_A7 perm p D)
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    (discCInf : ∀ k : Col.χ, CInfFramedDisc (b_D k))
    (targetSign targetFrameSign : Col.χ → ℤ) where
  G₀ : Col.χ → AnnularCInfFramedSphere M ∅
  v₁ : Col.χ → Euc 2
  v₂ : Col.χ → Euc 2
  r₀ : Col.χ → ℝ
  hr₀ : ∀ k, 0 < r₀ k
  hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1
  hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1
  hv_ne : ∀ k, v₁ k ≠ v₂ k
  δ_zone : Col.χ → ℝ
  hδ_zone_pos : ∀ k, 0 < δ_zone k
  hδ_zone_le1 : ∀ k, δ_zone k ≤ 1
  -- Local finiteness, regularity, and avoidance
  G₀_lf : LocallyFinite (fun k => Set.range (G₀ k).framing)
  G₀_bij : ∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((G₀ k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G₀ k) w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))
  G₀_avoid_Ocol : ∀ k, Set.range (G₀ k).framing ⊆ (⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen))ᶜ
  G₀_avoid_Osph_off_pole : ∀ k (w : SphereS2) (v : ClosedD2), w ≠ southPoleS2 →
    (G₀ k).framing (w, v) ∉ ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core
  -- Pole hits on `att (Col.pairY k)`, disjointness across `k` and between `v₁, v₂`, and signs
  G₀_pole_in_att : ∀ k (v : ClosedD2), (G₀ k).framing (southPoleS2, v) ∈ Set.range (att (Col.pairY k)).core ∧
    (G₀ k).framing (southPoleS2, v) ∉
      (⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen)) ∪
      ⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr (Col.pairY k)} : Set (ι ⊕ κ)),
        Set.range (SmoothOuterCollarSystem.sph belt att i).core
  G₀_pole_inj : ∀ k, Function.Injective (fun v : ClosedD2 => (G₀ k).framing (southPoleS2, v))
  G₀_pole_pw : Pairwise (Disjoint on fun k => Set.range (fun v : ClosedD2 => (G₀ k).framing (southPoleS2, v)))
  G₀_frameSign : ∀ k, step3AnnularFrameSign orient (G₀ k) southPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩ =
    targetFrameSign k
  gPos_pole_hit : ∀ k,
    let gP := (G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)
    (∃! x : SphereS2, (att (Col.pairY k)).core x = gP.core southPoleS2) ∧
    ∀ x : SphereS2, (att (Col.pairY k)).core x = gP.core southPoleS2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (Col.pairY k)) x)
        (annularSphereLocalCoreMap4D gP southPoleS2) (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) =
        targetSign k
  gNeg_base_pole_hit : ∀ k,
    let gN0 := (G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)
    (∃! x : SphereS2, (att (Col.pairY k)).core x = gN0.core southPoleS2) ∧
    ∀ x : SphereS2, (att (Col.pairY k)).core x = gN0.core southPoleS2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (Col.pairY k)) x)
        (annularSphereLocalCoreMap4D gN0 southPoleS2) (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) =
        targetSign k
  -- Self and mutual intersections of `(gPos k, gNeg k)`
  hfin_PP : ∀ k, {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
    ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 =
    ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2}.Finite
  hfin_NN : ∀ k, {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
    ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.1 =
    ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2}.Finite
  hfin_PN : ∀ k, {q : SphereS2 × SphereS2 |
    ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 =
    ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2}.Finite
  htr_PP : ∀ k (q : SphereS2 × SphereS2), q.1 ≠ q.2 →
    ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 =
    ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1)
      (annularSphereLocalCoreMap4D ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  htr_NN : ∀ k (q : SphereS2 × SphereS2), q.1 ≠ q.2 →
    ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.1 =
    ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.1)
      (annularSphereLocalCoreMap4D ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  htr_PN : ∀ k (q : SphereS2 × SphereS2),
    ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 =
    ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D ((G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1)
      (annularSphereLocalCoreMap4D ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hsum_self : ∀ k,
    let gP := (G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)
    let gN := ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2} := (hfin_PP k).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN.core q.1 = gN.core q.2} := (hfin_NN k).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | gP.core q.1 = gN.core q.2} := (hfin_PN k).fintype
    (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1.1)
        (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN.core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gN q.1.1)
        (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    2 * (∑ q : {q : SphereS2 × SphereS2 | gP.core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1.1)
        (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  -- Disc vs partner intersections
  disc_gP_fin : ∀ k₁ k₂, {q : ClosedD2 × SphereS2 |
    (discCInf k₁).core q.1 = ((G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite
  disc_gN_fin : ∀ k₁ k₂, {q : ClosedD2 × SphereS2 |
    (discCInf k₁).core q.1 = ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D.core q.2}.Finite
  disc_gP_tr : ∀ k₁ k₂ (q : ClosedD2 × SphereS2),
    (discCInf k₁).core q.1 = ((G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
      (annularSphereLocalCoreMap4D ((G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
      q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  disc_gN_tr : ∀ k₁ k₂ (q : ClosedD2 × SphereS2),
    (discCInf k₁).core q.1 = ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D.core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
      (annularSphereLocalCoreMap4D ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D q.2)
      q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  disc_g_cancel : ∀ k₁ k₂,
    let gP := (G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
    let gN := ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gP.core q.2} := (disc_gP_fin k₁ k₂).fintype
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gN.core q.2} := (disc_gN_fin k₁ k₂).fintype
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gP.core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (annularSphereLocalCoreMap4D gP q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (annularSphereLocalCoreMap4D gN q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0
  -- Cross-partner (`k₁ ≠ k₂`) intersections and total four-term cancellation!
  cross_PP_fin : ∀ k₁ k₂, k₁ ≠ k₂ → {q : SphereS2 × SphereS2 |
    ((G₀ k₁).shiftFrame (v₁ k₁) (r₀ k₁) (hr₀ k₁) (hb₁ k₁)).core q.1 =
    ((G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite
  cross_PN_fin : ∀ k₁ k₂, k₁ ≠ k₂ → {q : SphereS2 × SphereS2 |
    ((G₀ k₁).shiftFrame (v₁ k₁) (r₀ k₁) (hr₀ k₁) (hb₁ k₁)).core q.1 =
    ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D.core q.2}.Finite
  cross_NP_fin : ∀ k₁ k₂, k₁ ≠ k₂ → {q : SphereS2 × SphereS2 |
    ((G₀ k₁).shiftFrame (v₂ k₁) (r₀ k₁) (hr₀ k₁) (hb₂ k₁)).reverseOrientZ4D.core q.1 =
    ((G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite
  cross_NN_fin : ∀ k₁ k₂, k₁ ≠ k₂ → {q : SphereS2 × SphereS2 |
    ((G₀ k₁).shiftFrame (v₂ k₁) (r₀ k₁) (hr₀ k₁) (hb₂ k₁)).reverseOrientZ4D.core q.1 =
    ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D.core q.2}.Finite
  cross_PP_tr : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ q : SphereS2 × SphereS2,
    ((G₀ k₁).shiftFrame (v₁ k₁) (r₀ k₁) (hr₀ k₁) (hb₁ k₁)).core q.1 =
    ((G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D ((G₀ k₁).shiftFrame (v₁ k₁) (r₀ k₁) (hr₀ k₁) (hb₁ k₁)) q.1)
      (annularSphereLocalCoreMap4D ((G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  cross_PN_tr : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ q : SphereS2 × SphereS2,
    ((G₀ k₁).shiftFrame (v₁ k₁) (r₀ k₁) (hr₀ k₁) (hb₁ k₁)).core q.1 =
    ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D.core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D ((G₀ k₁).shiftFrame (v₁ k₁) (r₀ k₁) (hr₀ k₁) (hb₁ k₁)) q.1)
      (annularSphereLocalCoreMap4D ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  cross_NP_tr : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ q : SphereS2 × SphereS2,
    ((G₀ k₁).shiftFrame (v₂ k₁) (r₀ k₁) (hr₀ k₁) (hb₂ k₁)).reverseOrientZ4D.core q.1 =
    ((G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D ((G₀ k₁).shiftFrame (v₂ k₁) (r₀ k₁) (hr₀ k₁) (hb₂ k₁)).reverseOrientZ4D q.1)
      (annularSphereLocalCoreMap4D ((G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  cross_NN_tr : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ q : SphereS2 × SphereS2,
    ((G₀ k₁).shiftFrame (v₂ k₁) (r₀ k₁) (hr₀ k₁) (hb₂ k₁)).reverseOrientZ4D.core q.1 =
    ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D.core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D ((G₀ k₁).shiftFrame (v₂ k₁) (r₀ k₁) (hr₀ k₁) (hb₂ k₁)).reverseOrientZ4D q.1)
      (annularSphereLocalCoreMap4D ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  cross_cancel : ∀ k₁ k₂ (hne : k₁ ≠ k₂),
    let gP1 := (G₀ k₁).shiftFrame (v₁ k₁) (r₀ k₁) (hr₀ k₁) (hb₁ k₁)
    let gN1 := ((G₀ k₁).shiftFrame (v₂ k₁) (r₀ k₁) (hr₀ k₁) (hb₂ k₁)).reverseOrientZ4D
    let gP2 := (G₀ k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
    let gN2 := ((G₀ k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
    annularAlgInter orient gP1 gP2 (cross_PP_fin k₁ k₂ hne) +
    annularAlgInter orient gP1 gN2 (cross_PN_fin k₁ k₂ hne) +
    annularAlgInter orient gN1 gP2 (cross_NP_fin k₁ k₂ hne) +
    annularAlgInter orient gN1 gN2 (cross_NN_fin k₁ k₂ hne) = 0
  -- Quantitative Möbius zone guarantee: for ALL `0 < δ ≤ δ_zone k`, every intersection on `gPos`/`gNeg` lies in retained cap!
  zone_gP_of_mobius : ∀ k (δ : ℝ) (hδ : 0 < δ), δ ≤ δ_zone k → ∀ w : SphereS2,
    let w' : SphereS2 := ⟨mobiusBoostZ (mobiusSouthParam δ) w.1,
      mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one hδ) w⟩
    let gP := (G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)
    let gN := ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D
    ((∃ w₂ : SphereS2, w' ≠ w₂ ∧ gP.core w' = gP.core w₂) ∨
     (∃ w₂ : SphereS2, gP.core w' = gN.core w₂) ∨
     (∃ (l : Col.χ) (u : ClosedD2), (discCInf l).core u = gP.core w') ∨
     (∃ (k' : Col.χ), k' ≠ k ∧
       ((∃ w₂ : SphereS2, ((G₀ k').shiftFrame (v₁ k') (r₀ k') (hr₀ k') (hb₁ k')).core w₂ = gP.core w') ∨
        (∃ w₂ : SphereS2, ((G₀ k').shiftFrame (v₂ k') (r₀ k') (hr₀ k') (hb₂ k')).reverseOrientZ4D.core w₂ = gP.core w')))) →
    -1 / 4 < w.1 2
  zone_gN_of_mobius : ∀ k (δ : ℝ) (hδ : 0 < δ), δ ≤ δ_zone k → ∀ w : SphereS2,
    let w' : SphereS2 := ⟨mobiusBoostZ (-mobiusSouthParam δ) w.1,
      mobiusBoostZ_mem_sphere (by rw [abs_neg]; exact mobiusSouthParam_abs_lt_one hδ) w⟩
    let gP := (G₀ k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)
    let gN := ((G₀ k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D
    ((∃ w₂ : SphereS2, w' ≠ w₂ ∧ gN.core w' = gN.core w₂) ∨
     (∃ w₂ : SphereS2, gP.core w₂ = gN.core w') ∨
     (∃ (l : Col.χ) (u : ClosedD2), (discCInf l).core u = gN.core w') ∨
     (∃ (k' : Col.χ), k' ≠ k ∧
       ((∃ w₂ : SphereS2, ((G₀ k').shiftFrame (v₁ k') (r₀ k') (hr₀ k') (hb₁ k')).core w₂ = gN.core w') ∨
        (∃ w₂ : SphereS2, ((G₀ k').shiftFrame (v₂ k') (r₀ k') (hr₀ k') (hb₂ k')).reverseOrientZ4D.core w₂ = gN.core w')))) →
    w.1 2 < 1 / 4

private structure SinglePartnerState_c7
    (orient : SmoothOrientation4D M)
    {ι κ : Type} {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅} {perm : ι ≃ κ} {p : ι → M}
    (D : Step3GeometricDualPackage_A7 belt att)
    (Col : Step3OuterCollarAvoidingDuals_A7 perm p D)
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    (discCInf : ∀ k : Col.χ, CInfFramedDisc (b_D k))
    (U_car : Col.χ → Set M)
    (poleDisk : Col.χ → Set M)
    (targetSign targetFrameSign : Col.χ → ℤ)
    (k : Col.χ) where
  G₀ : AnnularCInfFramedSphere M ∅
  v₁ : Euc 2
  v₂ : Euc 2
  r₀ : ℝ
  hr₀ : 0 < r₀
  hb₁ : ‖v₁‖ + r₀ ≤ 1
  hb₂ : ‖v₂‖ + r₀ ≤ 1
  hv_ne : v₁ ≠ v₂
  hU : Set.range G₀.framing ⊆ U_car k
  hOcol : Set.range G₀.framing ⊆ (⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen))ᶜ
  hOsph : ∀ (w : SphereS2) (v : ClosedD2), w ≠ southPoleS2 →
    G₀.framing (w, v) ∉ ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core
  hpole_sub : Set.range (fun v : ClosedD2 => G₀.framing (southPoleS2, v)) ⊆ poleDisk k
  hpole_att : ∀ (v : ClosedD2), G₀.framing (southPoleS2, v) ∈ Set.range (att (Col.pairY k)).core ∧
    G₀.framing (southPoleS2, v) ∉
      (⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen)) ∪
      ⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr (Col.pairY k)} : Set (ι ⊕ κ)),
        Set.range (SmoothOuterCollarSystem.sph belt att i).core
  hpole_inj : Function.Injective (fun v : ClosedD2 => G₀.framing (southPoleS2, v))
  hbij : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (G₀.framing (w, v)) ∘ annularSphereLocalFramedMap4D G₀ w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))
  hfsign : step3AnnularFrameSign orient G₀ southPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩ = targetFrameSign k
  hgP_hit :
    let gP := G₀.shiftFrame v₁ r₀ hr₀ hb₁
    (∃! x : SphereS2, (att (Col.pairY k)).core x = gP.core southPoleS2) ∧
    ∀ x : SphereS2, (att (Col.pairY k)).core x = gP.core southPoleS2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (Col.pairY k)) x)
        (annularSphereLocalCoreMap4D gP southPoleS2) (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) =
        targetSign k
  hgN0_hit :
    let gN0 := G₀.shiftFrame v₂ r₀ hr₀ hb₂
    (∃! x : SphereS2, (att (Col.pairY k)).core x = gN0.core southPoleS2) ∧
    ∀ x : SphereS2, (att (Col.pairY k)).core x = gN0.core southPoleS2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (Col.pairY k)) x)
        (annularSphereLocalCoreMap4D gN0 southPoleS2) (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) =
        targetSign k
  hfin_PP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
    (G₀.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 = (G₀.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite
  hfin_NN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
    (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.1 =
    (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite
  hfin_PN : {q : SphereS2 × SphereS2 |
    (G₀.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
    (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite
  htr_PP : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 →
    (G₀.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 = (G₀.shiftFrame v₁ r₀ hr₀ hb₁).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G₀.shiftFrame v₁ r₀ hr₀ hb₁) q.1)
      (annularSphereLocalCoreMap4D (G₀.shiftFrame v₁ r₀ hr₀ hb₁) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  htr_NN : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 →
    (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.1 =
    (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.1)
      (annularSphereLocalCoreMap4D (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  htr_PN : ∀ q : SphereS2 × SphereS2,
    (G₀.shiftFrame v₁ r₀ hr₀ hb₁).core q.1 =
    (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G₀.shiftFrame v₁ r₀ hr₀ hb₁) q.1)
      (annularSphereLocalCoreMap4D (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hsum_self :
    let gP := G₀.shiftFrame v₁ r₀ hr₀ hb₁
    let gN := (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2} := hfin_PP.fintype
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN.core q.1 = gN.core q.2} := hfin_NN.fintype
    letI : Fintype {q : SphereS2 × SphereS2 | gP.core q.1 = gN.core q.2} := hfin_PN.fintype
    (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1.1)
        (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN.core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gN q.1.1)
        (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    2 * (∑ q : {q : SphereS2 × SphereS2 | gP.core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1.1)
        (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  disc_gP_fin : ∀ l, {q : ClosedD2 × SphereS2 |
    (discCInf l).core q.1 = (G₀.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite
  disc_gN_fin : ∀ l, {q : ClosedD2 × SphereS2 |
    (discCInf l).core q.1 = (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite
  disc_gP_tr : ∀ l (q : ClosedD2 × SphereS2),
    (discCInf l).core q.1 = (G₀.shiftFrame v₁ r₀ hr₀ hb₁).core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
      (annularSphereLocalCoreMap4D (G₀.shiftFrame v₁ r₀ hr₀ hb₁) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  disc_gN_tr : ∀ l (q : ClosedD2 × SphereS2),
    (discCInf l).core q.1 = (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
      (annularSphereLocalCoreMap4D (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  disc_g_cancel : ∀ l,
    let gP := G₀.shiftFrame v₁ r₀ hr₀ hb₁
    let gN := (G₀.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP.core q.2} := (disc_gP_fin l).fintype
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN.core q.2} := (disc_gN_fin l).fintype
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP.core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
        (annularSphereLocalCoreMap4D gP q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
        (annularSphereLocalCoreMap4D gN q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0

private def SinglePartnerState_c7.gPos
    {orient : SmoothOrientation4D M} {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅} {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {D : Step3GeometricDualPackage_A7 belt att}
    {Col : Step3OuterCollarAvoidingDuals_A7 perm p D}
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    {discCInf : ∀ k : Col.χ, CInfFramedDisc (b_D k)}
    {U_car poleDisk : Col.χ → Set M} {targetSign targetFrameSign : Col.χ → ℤ} {k : Col.χ}
    (s : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k) :
    AnnularCInfFramedSphere M ∅ :=
  s.G₀.shiftFrame s.v₁ s.r₀ s.hr₀ s.hb₁

private def SinglePartnerState_c7.gNeg
    {orient : SmoothOrientation4D M} {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅} {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {D : Step3GeometricDualPackage_A7 belt att}
    {Col : Step3OuterCollarAvoidingDuals_A7 perm p D}
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    {discCInf : ∀ k : Col.χ, CInfFramedDisc (b_D k)}
    {U_car poleDisk : Col.χ → Set M} {targetSign targetFrameSign : Col.χ → ℤ} {k : Col.χ}
    (s : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k) :
    AnnularCInfFramedSphere M ∅ :=
  (s.G₀.shiftFrame s.v₂ s.r₀ s.hr₀ s.hb₂).reverseOrientZ4D

private def PairwisePartnerProp_c7
    (orient : SmoothOrientation4D M)
    {ι κ : Type} {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅} {perm : ι ≃ κ} {p : ι → M}
    {D : Step3GeometricDualPackage_A7 belt att}
    {Col : Step3OuterCollarAvoidingDuals_A7 perm p D}
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    {discCInf : ∀ k : Col.χ, CInfFramedDisc (b_D k)}
    {U_car poleDisk : Col.χ → Set M} {targetSign targetFrameSign : Col.χ → ℤ}
    {k₁ k₂ : Col.χ}
    (s₁ : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k₁)
    (s₂ : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k₂) : Prop :=
  ∃ (hPP : {q : SphereS2 × SphereS2 | s₁.gPos.core q.1 = s₂.gPos.core q.2}.Finite)
    (hPN : {q : SphereS2 × SphereS2 | s₁.gPos.core q.1 = s₂.gNeg.core q.2}.Finite)
    (hNP : {q : SphereS2 × SphereS2 | s₁.gNeg.core q.1 = s₂.gPos.core q.2}.Finite)
    (hNN : {q : SphereS2 × SphereS2 | s₁.gNeg.core q.1 = s₂.gNeg.core q.2}.Finite),
    (∀ q : SphereS2 × SphereS2, s₁.gPos.core q.1 = s₂.gPos.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D s₁.gPos q.1)
        (annularSphereLocalCoreMap4D s₂.gPos q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
    (∀ q : SphereS2 × SphereS2, s₁.gPos.core q.1 = s₂.gNeg.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D s₁.gPos q.1)
        (annularSphereLocalCoreMap4D s₂.gNeg q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
    (∀ q : SphereS2 × SphereS2, s₁.gNeg.core q.1 = s₂.gPos.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D s₁.gNeg q.1)
        (annularSphereLocalCoreMap4D s₂.gPos q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
    (∀ q : SphereS2 × SphereS2, s₁.gNeg.core q.1 = s₂.gNeg.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D s₁.gNeg q.1)
        (annularSphereLocalCoreMap4D s₂.gNeg q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
    annularAlgInter orient s₁.gPos s₂.gPos hPP +
    annularAlgInter orient s₁.gPos s₂.gNeg hPN +
    annularAlgInter orient s₁.gNeg s₂.gPos hNP +
    annularAlgInter orient s₁.gNeg s₂.gNeg hNN = 0

omit [LocallyCompactSpace M] in
private lemma PairwisePartnerProp_c7.symm
    {orient : SmoothOrientation4D M} {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅} {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {D : Step3GeometricDualPackage_A7 belt att}
    {Col : Step3OuterCollarAvoidingDuals_A7 perm p D}
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    {discCInf : ∀ k : Col.χ, CInfFramedDisc (b_D k)}
    {U_car poleDisk : Col.χ → Set M} {targetSign targetFrameSign : Col.χ → ℤ}
    {k₁ k₂ : Col.χ}
    {s₁ : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k₁}
    {s₂ : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k₂}
    (h : PairwisePartnerProp_c7 orient s₁ s₂) :
    PairwisePartnerProp_c7 orient s₂ s₁ := by
  obtain ⟨hPP, hPN, hNP, hNN, htPP, htPN, htNP, htNN, hsum⟩ := h
  have hswap_fin : ∀ (A B : AnnularCInfFramedSphere M ∅),
      {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2}.Finite →
      {q : SphereS2 × SphereS2 | B.core q.1 = A.core q.2}.Finite := fun A B hf => by
    let e : {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2} ≃
        {q : SphereS2 × SphereS2 | B.core q.1 = A.core q.2} :=
      { toFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
        invFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let : Finite _ := hf.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)
  have hswap_tr : ∀ (A B : AnnularCInfFramedSphere M ∅),
      (∀ q : SphereS2 × SphereS2, A.core q.1 = B.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A q.1)
          (annularSphereLocalCoreMap4D B q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) →
      ∀ q : SphereS2 × SphereS2, B.core q.1 = A.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D B q.1)
          (annularSphereLocalCoreMap4D A q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := fun A B ht q hq => by
    rw [manifoldTransverseSign4D_swap_s3b orient
      (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm)]
    exact ht (q.2, q.1) hq.symm
  let hPP' := hswap_fin _ _ hPP
  let hPN' := hswap_fin _ _ hNP
  let hNP' := hswap_fin _ _ hPN
  let hNN' := hswap_fin _ _ hNN
  refine ⟨hPP', hPN', hNP', hNN', hswap_tr _ _ htPP, hswap_tr _ _ htNP, hswap_tr _ _ htPN, hswap_tr _ _ htNN, ?_⟩
  rw [annularAlgInter_comm_A7 orient s₁.gPos s₂.gPos hPP hPP',
    annularAlgInter_comm_A7 orient s₁.gNeg s₂.gPos hNP hPN',
    annularAlgInter_comm_A7 orient s₁.gPos s₂.gNeg hPN hNP',
    annularAlgInter_comm_A7 orient s₁.gNeg s₂.gNeg hNN hNN']
  linarith

omit [LocallyCompactSpace M] in
private lemma PairwisePartnerProp_c7.of_disjoint
    {orient : SmoothOrientation4D M} {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅} {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {D : Step3GeometricDualPackage_A7 belt att}
    {Col : Step3OuterCollarAvoidingDuals_A7 perm p D}
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    {discCInf : ∀ k : Col.χ, CInfFramedDisc (b_D k)}
    {U_car poleDisk : Col.χ → Set M} {targetSign targetFrameSign : Col.χ → ℤ}
    {k₁ k₂ : Col.χ}
    {s₁ : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k₁}
    {s₂ : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k₂}
    (hdisj : Disjoint (Set.range s₁.G₀.framing) (Set.range s₂.G₀.framing)) :
    PairwisePartnerProp_c7 orient s₁ s₂ := by
  have hP1 : Set.range s₁.gPos.core ⊆ Set.range s₁.G₀.framing :=
    s₁.gPos.range_core_subset.trans (s₁.G₀.shiftFrame_range_subset _ _ _ _)
  have hN1 : Set.range s₁.gNeg.core ⊆ Set.range s₁.G₀.framing :=
    s₁.gNeg.range_core_subset.trans ((AnnularCInfFramedSphere.reverseOrientZ4D_range_framing _).subset.trans
      (s₁.G₀.shiftFrame_range_subset _ _ _ _))
  have hP2 : Set.range s₂.gPos.core ⊆ Set.range s₂.G₀.framing :=
    s₂.gPos.range_core_subset.trans (s₂.G₀.shiftFrame_range_subset _ _ _ _)
  have hN2 : Set.range s₂.gNeg.core ⊆ Set.range s₂.G₀.framing :=
    s₂.gNeg.range_core_subset.trans ((AnnularCInfFramedSphere.reverseOrientZ4D_range_framing _).subset.trans
      (s₂.G₀.shiftFrame_range_subset _ _ _ _))
  obtain ⟨hPP, hzPP⟩ := step3_annularAlgInter_zero_of_disjoint orient s₁.gPos s₂.gPos (hdisj.mono hP1 hP2)
  obtain ⟨hPN, hzPN⟩ := step3_annularAlgInter_zero_of_disjoint orient s₁.gPos s₂.gNeg (hdisj.mono hP1 hN2)
  obtain ⟨hNP, hzNP⟩ := step3_annularAlgInter_zero_of_disjoint orient s₁.gNeg s₂.gPos (hdisj.mono hN1 hP2)
  obtain ⟨hNN, hzNN⟩ := step3_annularAlgInter_zero_of_disjoint orient s₁.gNeg s₂.gNeg (hdisj.mono hN1 hN2)
  refine ⟨hPP, hPN, hNP, hNN,
    fun q hq => ((Set.disjoint_left.mp (hdisj.mono hP1 hP2) ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩)).elim,
    fun q hq => ((Set.disjoint_left.mp (hdisj.mono hP1 hN2) ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩)).elim,
    fun q hq => ((Set.disjoint_left.mp (hdisj.mono hN1 hP2) ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩)).elim,
    fun q hq => ((Set.disjoint_left.mp (hdisj.mono hN1 hN2) ⟨q.1, rfl⟩ ⟨q.2, hq.symm⟩)).elim, ?_⟩
  rw [hzPP, hzPN, hzNP, hzNN]; norm_num

/-- **Close7 Module 2 Main Theorem (`exists_step3_genericPartnerFamily_c7`)**:
Produces the complete generic transversal partner family `Step3GenericPartnerFamily5D` with
countably-inducted self/mutual/disc/cross-partner transversality, cancellation, pole-hit
disjointness, prescribed orientations, and quantitative Möbius retained-cap zone control. -/
theorem exists_step3_genericPartnerFamily_c7
    (orient : SmoothOrientation4D M)
    {ι κ : Type} {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅} {perm : ι ≃ κ} {p : ι → M}
    (D : Step3GeometricDualPackage_A7 belt att)
    (Col : Step3OuterCollarAvoidingDuals_A7 perm p D)
    (hreg : ∀ (j : κ) (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D.dual (Sum.inr j)).framing (w, v)) ∘
        annularSphereLocalFramedMap4D (D.dual (Sum.inr j)) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hatt_inj : ∀ j : κ, Function.Injective (att j).core)
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    (discCInf : ∀ k : Col.χ, CInfFramedDisc (b_D k))
    (hdisc_lf : LocallyFinite (fun k => Set.range (discCInf k).core))
    (hdisc_bdy_Ocol : ∀ k, Set.range (b_D k).map ⊆ ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen))
    (hdisc_avoid_Osph : ∀ k (u : ClosedD2), (discCInf k).core u ∉
      ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core)
    (targetSign targetFrameSign : Col.χ → ℤ)
    (htS : ∀ k, targetSign k = 1 ∨ targetSign k = -1)
    (htF : ∀ k, targetFrameSign k = 1 ∨ targetFrameSign k = -1) :
    Nonempty (Step3GenericPartnerFamily5D orient D Col discCInf targetSign targetFrameSign) := by
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let Ocol : Set M := ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen)
  let Osph : Set M := ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core
  have hOcol_cl : IsClosed Ocol := Col.C.φ_lf.closure.isClosed_iUnion fun _ => isClosed_closure
  have hsf_lf : LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph belt att i).core) :=
    D.sph_framing_lf.subset fun i => (SmoothOuterCollarSystem.sph belt att i).range_core_subset
  have hOsph_cl : IsClosed Osph := hsf_lf.isClosed_iUnion fun i =>
    (isCompact_range (SmoothOuterCollarSystem.sph belt att i).core.continuous).isClosed
  -- Step 1: Build the oriented, fiber-separated base partners `g_ord` and locally finite open carriers `U_car`.
  obtain ⟨g_ord, _, hg_lf, hg_Ocol, hg_avoid_Osph, hg_sp, hg_inj, hg_pw_sp, hg_bij, hg_shift, hg_fsign⟩ :=
    exists_step3_orientedSeparatedPartners_c7 orient D Col hreg hatt_inj targetSign targetFrameSign htS htF
  let poleDisk (k : Col.χ) : Set M := Set.range (fun v : ClosedD2 => (g_ord k).framing (southPoleS2, v))
  obtain ⟨U_car, hU_open, hg_sub_U, hU_cpt, hU_lf⟩ := exists_step3_local_perturbation_carriers
    (fun k => Set.range (g_ord k).framing)
    (fun k => isCompact_range (g_ord k).framing.continuous) hg_lf
  -- Step 2: Countably enumerate `Col.χ` via `Col.C.φ_lf`.
  have hχ_cnt : Countable Col.χ := countable_of_locallyFinite_nonempty_A7 Col.C.φ_lf fun k => by
    let z : Euc4 := Core.mkEuc4 0 2 0 0
    have hzcol : z ∈ whitneyModelOuterCollar := by
      change (|(0 : ℝ)| ≤ 3 / 2 ∧ |(2 : ℝ)| ≤ 3 ∧ (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 1) ∧ (1 / 8 : ℝ) ^ 2 ≤ 0 ^ 2 + (2 - 3 / 2) ^ 2
      norm_num
    exact ⟨Col.C.φ k z, z, whitneyModelOuterCollar_subset_outerThickOpen' hzcol, rfl⟩
  let encχ : Encodable Col.χ := Encodable.ofCountable Col.χ
  let eχ : Col.χ ↪ ℕ := ⟨encχ.encode, encχ.encode_injective⟩
  -- Step 3: Single-step inductive extension helper for a given `k : Col.χ` and previously built states `f`.
  have hstep_single : ∀ (n : ℕ)
      (f : ∀ k' : Col.χ, eχ k' < n →
        SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k')
      (k : Col.χ) (hek : eχ k = n),
      ∃ s : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k,
        ∀ k' (hk' : eχ k' < n), PairwisePartnerProp_c7 orient (f k' hk') s := by
    intro n f k hek
    -- Collect the FINITE set of previous indices `k'` whose carrier closure meets `closure (U_car k)`
    have hfin_prev_raw : {k' : Col.χ | (closure (U_car k') ∩ closure (U_car k)).Nonempty}.Finite :=
      hU_lf.finite_nonempty_inter_compact (hU_cpt k)
    let S_prev : Set Col.χ := {k' : Col.χ | eχ k' < n ∧ (closure (U_car k') ∩ closure (U_car k)).Nonempty}
    have hS_prev_fin : S_prev.Finite := hfin_prev_raw.subset fun _ h => h.2
    let : Fintype S_prev := hS_prev_fin.fintype
    let eqPrev := Fintype.equivFin S_prev
    let m_prev : ℕ := Fintype.card S_prev
    -- Collect the FINITE set of discs `l` whose core meets `closure (U_car k)`
    let S_disc : Set Col.χ := {l : Col.χ | (Set.range (discCInf l).core ∩ closure (U_car k)).Nonempty}
    have hS_disc_fin : S_disc.Finite := hdisc_lf.finite_nonempty_inter_compact (hU_cpt k)
    let : Fintype S_disc := hS_disc_fin.fintype
    let eqDisc := Fintype.equivFin S_disc
    let n_disc : ℕ := Fintype.card S_disc
    -- Assemble target arrays `T : Fin (m_prev + m_prev)` and `F : Fin n_disc`
    let T_arr : Fin (m_prev + m_prev) → AnnularCInfFramedSphere M ∅ := fun b =>
      if hb : b.1 < m_prev then
        let p' := eqPrev.symm ⟨b.1, hb⟩
        (f p'.1 p'.2.1).gPos
      else
        let p' := eqPrev.symm ⟨b.1 - m_prev, by omega⟩
        (f p'.1 p'.2.1).gNeg
    let b_arr : Fin n_disc → FramedDiskBoundary M K_D := fun j => b_D (eqDisc.symm j).1
    let F_arr : ∀ j : Fin n_disc, CInfFramedDisc (b_arr j) := fun j => discCInf (eqDisc.symm j).1
    -- Verify hypotheses of `exists_annular_generic_rel_southPole_4d` for `g_ord k`!
    let W_open : Set M := U_car k ∩ Ocolᶜ
    have hW_open : IsOpen W_open := (hU_open k).inter hOcol_cl.isOpen_compl
    have hg_W : Set.range (g_ord k).framing ⊆ W_open := subset_inter (hg_sub_U k) (hg_Ocol k)
    have hg_pole_iso : ∀ w : SphereS2, (g_ord k).core w = (g_ord k).core southPoleS2 → w = southPoleS2 := by
      intro w hw
      by_contra hne
      exact hg_avoid_Osph k w z₀ hne (hw.symm ▸ mem_iUnion.mpr ⟨Sum.inr (Col.pairY k), (hg_sp k z₀).1⟩)
    have hT_avoid_pole : ∀ b : Fin (m_prev + m_prev), (g_ord k).core southPoleS2 ∉ Set.range (T_arr b).core := by
      intro b ⟨w, hw⟩
      have hsp_in_Osph : (g_ord k).core southPoleS2 ∈ Osph :=
        mem_iUnion.mpr ⟨Sum.inr (Col.pairY k), (hg_sp k z₀).1⟩
      have hsp_in_pd : (g_ord k).core southPoleS2 ∈ poleDisk k := ⟨z₀, rfl⟩
      dsimp only [T_arr] at hw
      split_ifs at hw with hb
      · let p' := eqPrev.symm ⟨b.1, hb⟩
        have hkne : p'.1 ≠ k := fun h => by have := p'.2.1; rw [h, hek] at this; exact lt_irrefl _ this
        by_cases hws : w = southPoleS2
        · subst hws
          have hmem' : (f p'.1 p'.2.1).gPos.core southPoleS2 ∈ poleDisk p'.1 :=
            (f p'.1 p'.2.1).hpole_sub ⟨⟨(f p'.1 p'.2.1).v₁ + (f p'.1 p'.2.1).r₀ • 0, _⟩, rfl⟩
          exact Set.disjoint_left.mp (hg_pw_sp hkne) (hw ▸ hmem') hsp_in_pd
        · exact (f p'.1 p'.2.1).hOsph w _ hws (hw.symm ▸ hsp_in_Osph)
      · let p' := eqPrev.symm ⟨b.1 - m_prev, by omega⟩
        have hkne : p'.1 ≠ k := fun h => by have := p'.2.1; rw [h, hek] at this; exact lt_irrefl _ this
        by_cases hws : reflectZSphereS2 w = southPoleS2
        · have hmem' : (f p'.1 p'.2.1).gNeg.core w ∈ poleDisk p'.1 := by
            change (f p'.1 p'.2.1).G₀.framing (reflectZSphereS2 w, _) ∈ poleDisk p'.1
            rw [hws]; exact (f p'.1 p'.2.1).hpole_sub ⟨_, rfl⟩
          exact Set.disjoint_left.mp (hg_pw_sp hkne) (hw ▸ hmem') hsp_in_pd
        · exact (f p'.1 p'.2.1).hOsph (reflectZSphereS2 w) _ hws (hw.symm ▸ hsp_in_Osph)
    have hF_avoid_pole : ∀ j : Fin n_disc, (g_ord k).core southPoleS2 ∉ Set.range (F_arr j).core := by
      intro j ⟨u, hu⟩
      have hsp_Osph : (g_ord k).core southPoleS2 ∈ Osph :=
        mem_iUnion.mpr ⟨Sum.inr (Col.pairY k), (hg_sp k z₀).1⟩
      exact hdisc_avoid_Osph (eqDisc.symm j).1 u (hu.symm ▸ hsp_Osph)
    have hF_bdy_out : ∀ j : Fin n_disc, Set.range (b_arr j).map ⊆ W_openᶜ := fun j m hm hW =>
      hW.2 (hdisc_bdy_Ocol (eqDisc.symm j).1 hm)
    -- Apply Module 1 (`exists_annular_generic_rel_southPole_4d`)!
    obtain ⟨G_gen, r_sc, η_fix, hr_sc_pos, hr_sc_le1, hη_fix_pos, hG_fix_fr, hG_fix_ext,
        hG_W, hG_Osph, hG_bij, hG_self_fin, hG_self_tr, hG_T, hG_F⟩ :=
      exists_annular_generic_rel_southPole_4d (g_ord k) (hg_bij k) hW_open hg_W hOsph_cl
        (hg_avoid_Osph k) hg_pole_iso T_arr hT_avoid_pole F_arr hF_avoid_pole hF_bdy_out
    -- Collect the FINITE set of all intersection parameters on `G_gen` (all avoid `southPoleS2`!)
    let S_bad : Set SphereS2 :=
      (Prod.fst '' {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G_gen.core q.1 = G_gen.core q.2}) ∪
      (Prod.snd '' {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G_gen.core q.1 = G_gen.core q.2}) ∪
      (⋃ b : Fin (m_prev + m_prev), Prod.snd '' {q : SphereS2 × SphereS2 | (T_arr b).core q.1 = G_gen.core q.2}) ∪
      (⋃ j : Fin n_disc, Prod.snd '' {q : ClosedD2 × SphereS2 | (F_arr j).core q.1 = G_gen.core q.2})
    have hS_bad_fin : S_bad.Finite :=
      (((hG_self_fin.image Prod.fst).union (hG_self_fin.image Prod.snd)).union
        (Set.finite_iUnion fun b => (hG_T b).1.image Prod.snd)).union
        (Set.finite_iUnion fun j => (hG_F j).1.image Prod.snd)
    have hG_sp_eq : G_gen.core southPoleS2 = (g_ord k).core southPoleS2 := by
      have h1 := hG_fix_fr southPoleS2 z₀ (by change (-1 : ℝ) ≤ -1 + η_fix; linarith)
      exact h1.trans (congrArg (g_ord k).framing (Prod.ext rfl (Subtype.ext (by simp [z₀]))))
    have hS_bad_no_sp : southPoleS2 ∉ S_bad := by
      have hsp_Osph : (g_ord k).core southPoleS2 ∈ Osph :=
        mem_iUnion.mpr ⟨Sum.inr (Col.pairY k), (hg_sp k z₀).1⟩
      rintro (((⟨q, ⟨hne, hq⟩, hfst⟩ | ⟨q, ⟨hne, hq⟩, hsnd⟩) | hT) | hF)
      · have hq1 : q.1 = southPoleS2 := hfst
        rw [hq1, hG_sp_eq] at hq
        exact hG_Osph q.2 z₀ (fun h => hne (hq1.trans h.symm)) (hq ▸ hsp_Osph)
      · have hq2 : q.2 = southPoleS2 := hsnd
        rw [hq2, hG_sp_eq] at hq
        exact hG_Osph q.1 z₀ (fun h => hne (h.trans hq2.symm)) (hq.symm ▸ hsp_Osph)
      · rcases mem_iUnion.mp hT with ⟨b, q, hq, hsnd⟩
        change (T_arr b).core q.1 = G_gen.core q.2 at hq
        have hq2 : q.2 = southPoleS2 := hsnd
        rw [hq2, hG_sp_eq] at hq
        exact hT_avoid_pole b ⟨q.1, hq⟩
      · rcases mem_iUnion.mp hF with ⟨j, q, hq, hsnd⟩
        change (F_arr j).core q.1 = G_gen.core q.2 at hq
        have hq2 : q.2 = southPoleS2 := hsnd
        rw [hq2, hG_sp_eq] at hq
        exact hF_avoid_pole j ⟨q.1, hq⟩
    -- Apply one pre-Möbius `Φ_pre` pushing ALL `S_bad` points into `-1/4 < z`!
    obtain ⟨δ_pre, hδ_pre_pos, _, hδ_pre_zone⟩ := exists_delta_zone_of_finite_c7 hS_bad_fin hS_bad_no_sp
    obtain ⟨Φ_pre, hΦ_pre_to, _⟩ := exists_mobiusBoostZDiffeo (mobiusSouthParam_abs_lt_one hδ_pre_pos)
    have hΦ_pre_sp : Φ_pre.toHomeomorph southPoleS2 = southPoleS2 := Subtype.ext (by
      change Φ_pre.toFun southPoleS2.1 = southPoleS2.1
      rw [hΦ_pre_to]; exact mobiusBoostZ_southPole_c7 (mobiusSouthParam_abs_lt_one hδ_pre_pos))
    let G_pre : AnnularCInfFramedSphere M ∅ := G_gen.reparamS2 Φ_pre
    have hGpre_bij := G_gen.reparamS2_bijective_fderiv Φ_pre hG_bij
    have hGpre_self_fin : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G_pre.core q.1 = G_pre.core q.2}.Finite := by
      let e : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G_pre.core q.1 = G_pre.core q.2} ≃
          {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G_gen.core q.1 = G_gen.core q.2} :=
        { toFun := fun q => ⟨(Φ_pre.toHomeomorph q.1.1, Φ_pre.toHomeomorph q.1.2),
            ⟨fun h => q.2.1 (Φ_pre.toHomeomorph.injective h), q.2.2⟩⟩
          invFun := fun q => ⟨(Φ_pre.toHomeomorph.symm q.1.1, Φ_pre.toHomeomorph.symm q.1.2),
            ⟨fun h => q.2.1 (Φ_pre.toHomeomorph.symm.injective h), by
              change G_gen.core (Φ_pre.toHomeomorph (Φ_pre.toHomeomorph.symm q.1.1)) =
                G_gen.core (Φ_pre.toHomeomorph (Φ_pre.toHomeomorph.symm q.1.2))
              rw [Φ_pre.toHomeomorph.apply_symm_apply, Φ_pre.toHomeomorph.apply_symm_apply]; exact q.2.2⟩⟩
          left_inv := fun q => Subtype.ext (Prod.ext (Φ_pre.toHomeomorph.symm_apply_apply _) (Φ_pre.toHomeomorph.symm_apply_apply _))
          right_inv := fun q => Subtype.ext (Prod.ext (Φ_pre.toHomeomorph.apply_symm_apply _) (Φ_pre.toHomeomorph.apply_symm_apply _)) }
      let : Finite _ := hG_self_fin.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
    have hGpre_self_tr : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → G_pre.core q.1 = G_pre.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G_pre q.1)
          (annularSphereLocalCoreMap4D G_pre q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
      intro q hne hq
      have htr0 := hG_self_tr (Φ_pre.toHomeomorph q.1) (Φ_pre.toHomeomorph q.2)
        (fun h => hne (Φ_pre.toHomeomorph.injective h))
      have hne0 := manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_c7 orient
        (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq) htr0
      have h1 : annularSphereLocalCoreMap4D G_pre q.1 (sphereLocalCoord4D q.1) = G_gen.core (Φ_pre.toHomeomorph q.2) := by
        rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq
      rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ G_gen Φ_pre _ q.2 h1]
      have h2 : annularSphereLocalCoreMap4D G_gen (Φ_pre.toHomeomorph q.2) (sphereLocalCoord4D (Φ_pre.toHomeomorph q.2)) =
          annularSphereLocalCoreMap4D G_pre q.1 (sphereLocalCoord4D q.1) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm
      rw [manifoldTransverseSign4D_swap_s3b orient h2]
      have h3 : annularSphereLocalCoreMap4D G_gen (Φ_pre.toHomeomorph q.2) (sphereLocalCoord4D (Φ_pre.toHomeomorph q.2)) =
          G_gen.core (Φ_pre.toHomeomorph q.1) := by
        rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm
      rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ G_gen Φ_pre _ q.1 h3]
      have h4 : annularSphereLocalCoreMap4D G_gen (Φ_pre.toHomeomorph q.1) (sphereLocalCoord4D (Φ_pre.toHomeomorph q.1)) =
          annularSphereLocalCoreMap4D G_gen (Φ_pre.toHomeomorph q.2) (sphereLocalCoord4D (Φ_pre.toHomeomorph q.2)) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq
      rw [manifoldTransverseSign4D_swap_s3b orient h4]; exact hne0
    have hΦ_mob (w : SphereS2) : (⟨mobiusBoostZ (mobiusSouthParam δ_pre) w.1,
        mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one hδ_pre_pos) w⟩ : SphereS2) = Φ_pre.toHomeomorph w :=
      Subtype.ext (hΦ_pre_to w.1).symm
    have hGpre_self_zone : ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → G_pre.core q.1 = G_pre.core q.2 →
        -1 / 4 < q.1.1 2 ∧ -1 / 4 < q.2.1 2 := fun q hne hq =>
      ⟨hδ_pre_zone δ_pre hδ_pre_pos le_rfl q.1 (by
          rw [hΦ_mob]; exact Or.inl (Or.inl (Or.inl ⟨(Φ_pre.toHomeomorph q.1, Φ_pre.toHomeomorph q.2),
            ⟨fun h => hne (Φ_pre.toHomeomorph.injective h), hq⟩, rfl⟩))),
       hδ_pre_zone δ_pre hδ_pre_pos le_rfl q.2 (by
          rw [hΦ_mob]; exact Or.inl (Or.inl (Or.inr ⟨(Φ_pre.toHomeomorph q.1, Φ_pre.toHomeomorph q.2),
            ⟨fun h => hne (Φ_pre.toHomeomorph.injective h), hq⟩, rfl⟩)))⟩
    have hGpre_T_all : ∀ b : Fin (m_prev + m_prev),
        {q : SphereS2 × SphereS2 | (T_arr b).core q.1 = G_pre.core q.2}.Finite ∧
        (∀ y x : SphereS2, (T_arr b).core y = G_pre.core x →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T_arr b) y)
            (annularSphereLocalCoreMap4D G_pre x) (sphereLocalCoord4D y) (sphereLocalCoord4D x) ≠ 0) ∧
        (∀ y x : SphereS2, (T_arr b).core y = G_pre.core x → -1 / 4 < x.1 2) := fun b => by
      obtain ⟨hfinT, htrT, _⟩ := annular_pairInter_reparamS2_right_c7 orient (T_arr b) G_gen Φ_pre
        (hG_T b).1 (fun q hq => manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_c7 orient
          (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq)
          ((hG_T b).2 q.1 q.2))
      refine ⟨hfinT, fun y x hEq => htrT (y, x) hEq, fun y x hEq => ?_⟩
      exact hδ_pre_zone δ_pre hδ_pre_pos le_rfl x (by
        rw [hΦ_mob]; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨b, (y, Φ_pre.toHomeomorph x), hEq, rfl⟩)))
    have hGpre_F_all : ∀ j : Fin n_disc,
        {q : ClosedD2 × SphereS2 | (F_arr j).core q.1 = G_pre.core q.2}.Finite ∧
        (∀ (u : ClosedD2) (x : SphereS2), (F_arr j).core u = G_pre.core x → (u : Euc 2) ∈ OpenD2) ∧
        (∀ (u : ClosedD2) (x : SphereS2), (F_arr j).core u = G_pre.core x →
          manifoldTransverseSign4D orient (discCoreMap4D (F_arr j))
            (annularSphereLocalCoreMap4D G_pre x) u.1 (sphereLocalCoord4D x) ≠ 0) ∧
        (∀ (u : ClosedD2) (x : SphereS2), (F_arr j).core u = G_pre.core x → -1 / 4 < x.1 2) := fun j => by
      obtain ⟨hfinF, htrF, _⟩ := disc_annularInter_reparamS2_right_c7 orient (F_arr j) G_gen Φ_pre
        (hG_F j).1 (fun q hq => manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_c7 orient
          (by rw [annularSphereLocalCoreMap4D_apply_coord]
              exact ((F_arr j).extMap_eq (q.1, z₀)).trans hq) ((hG_F j).2.2 q.1 q.2))
      refine ⟨hfinF, fun u x hEq => (hG_F j).2.1 u (Φ_pre.toHomeomorph x) hEq,
        fun u x hEq => htrF (u, x) hEq, fun u x hEq => ?_⟩
      exact hδ_pre_zone δ_pre hδ_pre_pos le_rfl x (by
        rw [hΦ_mob]; exact Or.inr (mem_iUnion.mpr ⟨j, (u, Φ_pre.toHomeomorph x), hEq, rfl⟩))
    -- Apply `exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d`!
    obtain ⟨v₁, v₂, r₀, hr₀, hb₁, hb₂, _, _, _, hv_ne, _, _, _, _, _, _, hT_out, hF_out, hSelf_out⟩ :=
      exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d orient G_pre hGpre_bij
        hGpre_self_fin hGpre_self_tr hGpre_self_zone
        (k_obs := 0) Fin.elim0 (fun r => Fin.elim0 r) Fin.elim0 (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
        T_arr (fun b => (hGpre_T_all b).1) (fun b => (hGpre_T_all b).2.1) (fun b => (hGpre_T_all b).2.2)
        F_arr (fun j => (hGpre_F_all j).1) (fun j => (hGpre_F_all j).2.1)
        (fun j => (hGpre_F_all j).2.2.1) (fun j => (hGpre_F_all j).2.2.2) one_pos
    -- Verify local properties of `G_pre` and `(v₁, v₂, r₀)`
    have hGpre_W : Set.range G_pre.framing ⊆ W_open := by
      rw [AnnularCInfFramedSphere.reparamS2_range_framing]; exact hG_W
    have hGpre_Osph : ∀ (w : SphereS2) (v : ClosedD2), w ≠ southPoleS2 → G_pre.framing (w, v) ∉ Osph := by
      intro w v hw
      exact hG_Osph (Φ_pre.toHomeomorph w) v (fun h => hw (Φ_pre.toHomeomorph.injective (h.trans hΦ_pre_sp.symm)))
    have hGpre_sp_fr (v : ClosedD2) :
        G_pre.framing (southPoleS2, v) =
          (g_ord k).framing (southPoleS2, ⟨r_sc • v.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_sc_pos]
            have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2; nlinarith)⟩) := by
      change G_gen.framing (Φ_pre.toHomeomorph southPoleS2, v) = _
      rw [hΦ_pre_sp, hG_fix_fr southPoleS2 v (by change (-1 : ℝ) ≤ -1 + η_fix; linarith)]
      change (g_ord k).framing (southPoleS2, ⟨0 + r_sc • v.1, _⟩) = _
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
    have hGpre_pole_sub : Set.range (fun v : ClosedD2 => G_pre.framing (southPoleS2, v)) ⊆ poleDisk k := by
      rintro _ ⟨v, rfl⟩; dsimp only; rw [hGpre_sp_fr v]; exact ⟨_, rfl⟩
    have hGpre_pole_att : ∀ (v : ClosedD2), G_pre.framing (southPoleS2, v) ∈ Set.range (att (Col.pairY k)).core ∧
        G_pre.framing (southPoleS2, v) ∉ Ocol ∪
          ⋃ i ∈ ({i : ι ⊕ κ | i ≠ Sum.inr (Col.pairY k)} : Set (ι ⊕ κ)),
            Set.range (SmoothOuterCollarSystem.sph belt att i).core := fun v => by
      rw [hGpre_sp_fr v]; exact hg_sp k _
    have hGpre_pole_inj : Function.Injective (fun v : ClosedD2 => G_pre.framing (southPoleS2, v)) := by
      intro a b hab
      dsimp only at hab
      rw [hGpre_sp_fr a, hGpre_sp_fr b] at hab
      have h1 := congrArg Subtype.val (hg_inj k hab)
      exact Subtype.ext ((smul_right_injective (Euc 2) hr_sc_pos.ne') h1)
    have hGpre_fsign : step3AnnularFrameSign orient G_pre southPoleS2 z₀ = targetFrameSign k := by
      rw [step3AnnularFrameSign_reparamS2_c7 orient G_gen hG_bij Φ_pre southPoleS2 z₀, hΦ_pre_sp]
      let G0_sc := (g_ord k).shiftFrame 0 r_sc hr_sc_pos (by simpa using hr_sc_le1)
      have hev_fr : ∀ᶠ z in 𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D southPoleS2, z₀.1)),
          annularSphereLocalFramedMap4D G_gen southPoleS2 z = annularSphereLocalFramedMap4D G0_sc southPoleS2 z := by
        have hO : IsOpen {z : Euc4 | (sphereLocalParam4D southPoleS2 (euc4ToEuc2Prod z).1) 2 < -1 + η_fix} :=
          isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
            ((contDiff_sphereLocalParam4D southPoleS2).continuous.comp
              (continuous_fst.comp euc4ToEuc2ProdCLE_A6.continuous))) continuous_const
        have hmem : euc2ProdToEuc4 (sphereLocalCoord4D southPoleS2, z₀.1) ∈
            {z : Euc4 | (sphereLocalParam4D southPoleS2 (euc4ToEuc2Prod z).1) 2 < -1 + η_fix} := by
          change (sphereLocalParam4D southPoleS2 (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D southPoleS2, z₀.1))).1) 2 < -1 + η_fix
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]
          change (-1 : ℝ) < -1 + η_fix; linarith
        filter_upwards [hO.mem_nhds hmem] with z hz
        dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
        have hmem_s := sphereLocalParam4D_mem_sphere southPoleS2 (euc4ToEuc2Prod z).1
        exact hG_fix_ext _ _ (sphereLocalParam4D_ne_zero _ _) (by rw [unitVec3_of_mem_sphere hmem_s]; exact hz)
      rw [step3AnnularFrameSign_eq_of_local_extMap_c7 orient G_gen G0_sc southPoleS2 z₀
        (hG_bij southPoleS2 z₀) ((g_ord k).shiftFrame_bijective_fderiv (hg_bij k) 0 r_sc hr_sc_pos (by simpa using hr_sc_le1) southPoleS2 z₀)
        (hG_fix_fr southPoleS2 z₀ (by change (-1 : ℝ) ≤ -1 + η_fix; linarith)) hev_fr]
      rw [step3AnnularFrameSign_shiftFrame_c7 orient (g_ord k) (hg_bij k) 0 r_sc hr_sc_pos (by simpa using hr_sc_le1) southPoleS2 z₀]
      exact hg_fsign k
    have hshift_pole_hit : ∀ (v : Euc 2) (hb : ‖v‖ + r₀ ≤ 1),
        let gv := G_pre.shiftFrame v r₀ hr₀ hb
        (∃! x : SphereS2, (att (Col.pairY k)).core x = gv.core southPoleS2) ∧
        ∀ x : SphereS2, (att (Col.pairY k)).core x = gv.core southPoleS2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (Col.pairY k)) x)
            (annularSphereLocalCoreMap4D gv southPoleS2) (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) =
            targetSign k := by
      intro v hb
      let v' : Euc 2 := r_sc • v
      let r' : ℝ := r_sc * r₀
      have hr' : 0 < r' := mul_pos hr_sc_pos hr₀
      have hb' : ‖v'‖ + r' ≤ 1 := by
        dsimp only [v', r']
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_sc_pos]
        nlinarith
      let g_ord_sh := (g_ord k).shiftFrame v' r' hr' hb'
      obtain ⟨huniq_o, hsgn_o⟩ := hg_shift k v' r' hr' hb'
      have hcore_eq : (G_pre.shiftFrame v r₀ hr₀ hb).core southPoleS2 = g_ord_sh.core southPoleS2 := by
        let v_cl : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩
        have h1 : (G_pre.shiftFrame v r₀ hr₀ hb).core southPoleS2 = G_pre.framing (southPoleS2, v_cl) := by
          change G_pre.framing (southPoleS2, ⟨v + r₀ • 0, _⟩) = G_pre.framing (southPoleS2, v_cl)
          congr 1; exact Prod.ext rfl (Subtype.ext (by simp [v_cl]))
        rw [h1, hGpre_sp_fr v_cl]
        change (g_ord k).framing (southPoleS2, ⟨r_sc • v, _⟩) = (g_ord k).framing (southPoleS2, ⟨v' + r' • 0, _⟩)
        congr 1; exact Prod.ext rfl (Subtype.ext (by simp [v']))
      refine ⟨by simpa only [hcore_eq] using huniq_o, fun x hx => ?_⟩
      -- Transport across `Φ_pre` via `manifoldTransverseSign4D_annular_reparamS2_right`
      have hre : annularSphereLocalCoreMap4D (G_pre.shiftFrame v r₀ hr₀ hb) southPoleS2 =
          annularSphereLocalCoreMap4D ((G_gen.shiftFrame v r₀ hr₀ hb).reparamS2 Φ_pre) southPoleS2 := rfl
      rw [hre]
      have hEq1 : annularSphereLocalCoreMap4D (att (Col.pairY k)) x (sphereLocalCoord4D x) =
          (G_gen.shiftFrame v r₀ hr₀ hb).core (Φ_pre.toHomeomorph southPoleS2) := by
        rw [annularSphereLocalCoreMap4D_apply_coord]; exact hx
      rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ (G_gen.shiftFrame v r₀ hr₀ hb) Φ_pre _ southPoleS2 hEq1,
        hΦ_pre_sp]
      -- Near `sphereLocalCoord4D southPoleS2`, `G_gen.shiftFrame v r₀` agrees identically with `g_ord_sh`!
      have hev_core : annularSphereLocalCoreMap4D (G_gen.shiftFrame v r₀ hr₀ hb) southPoleS2 =ᶠ[𝓝 (sphereLocalCoord4D southPoleS2)]
          annularSphereLocalCoreMap4D g_ord_sh southPoleS2 := by
        have hO : IsOpen {u : Euc 2 | (sphereLocalParam4D southPoleS2 u) 2 < -1 + η_fix} :=
          isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
            (contDiff_sphereLocalParam4D southPoleS2).continuous) continuous_const
        have hmem : sphereLocalCoord4D southPoleS2 ∈ {u : Euc 2 | (sphereLocalParam4D southPoleS2 u) 2 < -1 + η_fix} := by
          change (sphereLocalParam4D southPoleS2 (sphereLocalCoord4D southPoleS2)) 2 < -1 + η_fix
          rw [sphereLocalParam4D_apply_coord]; change (-1 : ℝ) < -1 + η_fix; linarith
        filter_upwards [hO.mem_nhds hmem] with u hu
        have hms := sphereLocalParam4D_mem_sphere southPoleS2 u
        change G_gen.extMap (sphereLocalParam4D southPoleS2 u, v + r₀ • 0) =
          (g_ord k).extMap (sphereLocalParam4D southPoleS2 u, v' + r' • 0)
        rw [hG_fix_ext _ _ (sphereLocalParam4D_ne_zero _ _) (by rw [unitVec3_of_mem_sphere hms]; exact hu)]
        change (g_ord k).extMap (sphereLocalParam4D southPoleS2 u, 0 + r_sc • (v + r₀ • 0)) = _
        simp [v']
      have hsign_eq : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (Col.pairY k)) x)
          (annularSphereLocalCoreMap4D (G_gen.shiftFrame v r₀ hr₀ hb) southPoleS2)
          (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) =
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (Col.pairY k)) x)
          (annularSphereLocalCoreMap4D g_ord_sh southPoleS2)
          (sphereLocalCoord4D x) (sphereLocalCoord4D southPoleS2) := by
        unfold manifoldTransverseSign4D transverseSign transverseDiffMap
        dsimp only; rw [(hev_core.fun_comp _).fderiv_eq]
      rw [hsign_eq]
      exact hsgn_o x (hx.trans hcore_eq)
    -- Package disc intersections for ALL `l : Col.χ` (nearby via `hF_out`, far via disjointness)
    have hdisc_all : ∀ l : Col.χ,
        ∃ (hfinP : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G_pre.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite)
          (hfinN : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite),
          (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = (G_pre.shiftFrame v₁ r₀ hr₀ hb₁).core q.2 →
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
              (annularSphereLocalCoreMap4D (G_pre.shiftFrame v₁ r₀ hr₀ hb₁) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
          (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2 →
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
              (annularSphereLocalCoreMap4D (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
          (let gP := G_pre.shiftFrame v₁ r₀ hr₀ hb₁
           let gN := (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
           letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP.core q.2} := hfinP.fintype
           letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN.core q.2} := hfinN.fintype
           (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP.core q.2},
             manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
               (annularSphereLocalCoreMap4D gP q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
           (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN.core q.2},
             manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
               (annularSphereLocalCoreMap4D gN q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0) := by
      intro l
      let P_disc (l' : Col.χ) : Prop :=
        ∃ (hfinP : {q : ClosedD2 × SphereS2 | (discCInf l').core q.1 = (G_pre.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite)
          (hfinN : {q : ClosedD2 × SphereS2 | (discCInf l').core q.1 = (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite),
          (∀ q : ClosedD2 × SphereS2, (discCInf l').core q.1 = (G_pre.shiftFrame v₁ r₀ hr₀ hb₁).core q.2 →
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf l'))
              (annularSphereLocalCoreMap4D (G_pre.shiftFrame v₁ r₀ hr₀ hb₁) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
          (∀ q : ClosedD2 × SphereS2, (discCInf l').core q.1 = (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2 →
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf l'))
              (annularSphereLocalCoreMap4D (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
          (let gP := G_pre.shiftFrame v₁ r₀ hr₀ hb₁
           let gN := (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
           letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l').core q.1 = gP.core q.2} := hfinP.fintype
           letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l').core q.1 = gN.core q.2} := hfinN.fintype
           (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l').core q.1 = gP.core q.2},
             manifoldTransverseSign4D orient (discCoreMap4D (discCInf l'))
               (annularSphereLocalCoreMap4D gP q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
           (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l').core q.1 = gN.core q.2},
             manifoldTransverseSign4D orient (discCoreMap4D (discCInf l'))
               (annularSphereLocalCoreMap4D gN q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0)
      change P_disc l
      by_cases hl : l ∈ S_disc
      · let j := eqDisc ⟨l, hl⟩
        have hlj : (eqDisc.symm j).1 = l := by simp [j]
        have hPj : P_disc (eqDisc.symm j).1 := by
          obtain ⟨hfinP, hfinN, _, _, htrP, htrN, hcan⟩ := hF_out j
          exact ⟨hfinP, hfinN, htrP, htrN, hcan⟩
        exact hlj ▸ hPj
      · have hdisj_l : Disjoint (Set.range (discCInf l).core) (Set.range G_pre.framing) := by
          refine Set.disjoint_left.mpr fun m hm1 hm2 => hl ⟨m, hm1, subset_closure (hGpre_W hm2).1⟩
        have heP : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G_pre.shiftFrame v₁ r₀ hr₀ hb₁).core q.2} = ∅ := by
          ext q; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hq
          exact Set.disjoint_left.mp hdisj_l ⟨q.1, rfl⟩
            ((G_pre.shiftFrame_range_subset v₁ r₀ hr₀ hb₁) ((G_pre.shiftFrame v₁ r₀ hr₀ hb₁).range_core_subset ⟨q.2, hq.symm⟩))
        have heN : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2} = ∅ := by
          ext q; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hq
          exact Set.disjoint_left.mp hdisj_l ⟨q.1, rfl⟩
            ((G_pre.shiftFrame_range_subset v₂ r₀ hr₀ hb₂)
              ((AnnularCInfFramedSphere.reverseOrientZ4D_range_framing _).subset
                ((G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.range_core_subset ⟨q.2, hq.symm⟩)))
        have hfinP : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G_pre.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite :=
          heP.symm ▸ Set.finite_empty
        have hfinN : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite :=
          heN.symm ▸ Set.finite_empty
        refine ⟨hfinP, hfinN,
          fun q hq => ((heP ▸ (show q ∈ {q : ClosedD2 × SphereS2 | _} from hq) : q ∈ (∅ : Set _))).elim,
          fun q hq => ((heN ▸ (show q ∈ {q : ClosedD2 × SphereS2 | _} from hq) : q ∈ (∅ : Set _))).elim, ?_⟩
        dsimp only
        let : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G_pre.shiftFrame v₁ r₀ hr₀ hb₁).core q.2} := hfinP.fintype
        let : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2} := hfinN.fintype
        have hs1 : (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G_pre.shiftFrame v₁ r₀ hr₀ hb₁).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
              (annularSphereLocalCoreMap4D (G_pre.shiftFrame v₁ r₀ hr₀ hb₁) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0 :=
          Finset.sum_eq_zero fun q _ => (heP ▸ q.2 : q.1 ∈ (∅ : Set _)).elim
        have hs2 : (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
              (annularSphereLocalCoreMap4D (G_pre.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0 :=
          Finset.sum_eq_zero fun q _ => (heN ▸ q.2 : q.1 ∈ (∅ : Set _)).elim
        exact (congrArg₂ (· + ·) hs1 hs2).trans (add_zero 0)
    rcases hSelf_out with ⟨hfinPP, hfinNN, hfinPN, _, _, _, htrPP, htrNN, htrPN, hsumSelf⟩
    let s_new : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k :=
      { G₀ := G_pre
        v₁ := v₁
        v₂ := v₂
        r₀ := r₀
        hr₀ := hr₀
        hb₁ := hb₁
        hb₂ := hb₂
        hv_ne := hv_ne
        hU := hGpre_W.trans inter_subset_left
        hOcol := hGpre_W.trans inter_subset_right
        hOsph := hGpre_Osph
        hpole_sub := hGpre_pole_sub
        hpole_att := hGpre_pole_att
        hpole_inj := hGpre_pole_inj
        hbij := hGpre_bij
        hfsign := hGpre_fsign
        hgP_hit := hshift_pole_hit v₁ hb₁
        hgN0_hit := hshift_pole_hit v₂ hb₂
        hfin_PP := hfinPP
        hfin_NN := hfinNN
        hfin_PN := hfinPN
        htr_PP := htrPP
        htr_NN := htrNN
        htr_PN := htrPN
        hsum_self := hsumSelf
        disc_gP_fin := fun l => (hdisc_all l).choose
        disc_gN_fin := fun l => (hdisc_all l).choose_spec.choose
        disc_gP_tr := fun l => (hdisc_all l).choose_spec.choose_spec.1
        disc_gN_tr := fun l => (hdisc_all l).choose_spec.choose_spec.2.1
        disc_g_cancel := fun l => (hdisc_all l).choose_spec.choose_spec.2.2 }
    refine ⟨s_new, fun k' hk' => ?_⟩
    by_cases hnear : (closure (U_car k') ∩ closure (U_car k)).Nonempty
    · have hk'_mem : k' ∈ S_prev := ⟨hk', hnear⟩
      let idx_p := eqPrev ⟨k', hk'_mem⟩
      let bP : Fin (m_prev + m_prev) := ⟨idx_p.1, by omega⟩
      let bN : Fin (m_prev + m_prev) := ⟨m_prev + idx_p.1, by omega⟩
      have hTP : T_arr bP = (f k' hk').gPos := by
        dsimp only [T_arr, bP]; rw [dite_eq_left idx_p.2]
        have heq_p : eqPrev.symm ⟨idx_p.1, idx_p.2⟩ = ⟨k', hk'_mem⟩ := eqPrev.symm_apply_apply _
        rw [heq_p]
      have hTN : T_arr bN = (f k' hk').gNeg := by
        dsimp only [T_arr, bN]; rw [dite_eq_right (by omega)]
        have hsub : (⟨m_prev + idx_p.1 - m_prev, by omega⟩ : Fin m_prev) = idx_p := Fin.ext (by simp)
        rw [hsub]; have heq_p : eqPrev.symm idx_p = ⟨k', hk'_mem⟩ := eqPrev.symm_apply_apply _
        rw [heq_p]
      let P_T (A : AnnularCInfFramedSphere M ∅) : Prop :=
        ∃ (hP : {q : SphereS2 × SphereS2 | A.core q.1 = s_new.gPos.core q.2}.Finite)
          (hN : {q : SphereS2 × SphereS2 | A.core q.1 = s_new.gNeg.core q.2}.Finite),
          (∀ q : SphereS2 × SphereS2, A.core q.1 = s_new.gPos.core q.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A q.1)
              (annularSphereLocalCoreMap4D s_new.gPos q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
          (∀ q : SphereS2 × SphereS2, A.core q.1 = s_new.gNeg.core q.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A q.1)
              (annularSphereLocalCoreMap4D s_new.gNeg q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
          annularAlgInter orient A s_new.gPos hP + annularAlgInter orient A s_new.gNeg hN = 0
      have hP1 : P_T (f k' hk').gPos := hTP ▸ (by
        obtain ⟨hP, hN, _, _, htP, htN, hsum⟩ := hT_out bP
        exact ⟨hP, hN, htP, htN, hsum⟩ : P_T (T_arr bP))
      have hP2 : P_T (f k' hk').gNeg := hTN ▸ (by
        obtain ⟨hP, hN, _, _, htP, htN, hsum⟩ := hT_out bN
        exact ⟨hP, hN, htP, htN, hsum⟩ : P_T (T_arr bN))
      obtain ⟨hPP, hPN, htPP, htPN, hsum1⟩ := hP1
      obtain ⟨hNP, hNN, htNP, htNN, hsum2⟩ := hP2
      refine ⟨hPP, hPN, hNP, hNN, htPP, htPN, htNP, htNN, ?_⟩
      linarith
    · apply PairwisePartnerProp_c7.of_disjoint
      refine Set.disjoint_left.mpr fun m hm1 hm2 => hnear ⟨m, subset_closure ((f k' hk').hU hm1), subset_closure (s_new.hU hm2)⟩
  -- Step 4: Run `Nat.rec` over `n : ℕ` to build coherent partial assignments `state n`!
  let StepObj (n : ℕ) :=
    { f : ∀ k : Col.χ, eχ k < n →
        SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k //
      ∀ (k₁ k₂ : Col.χ) (h₁ : eχ k₁ < n) (h₂ : eχ k₂ < n), k₁ ≠ k₂ →
        PairwisePartnerProp_c7 orient (f k₁ h₁) (f k₂ h₂) }
  let stepFn : ∀ m : ℕ, StepObj m → StepObj (m + 1) := fun m ih =>
    if hex_k : ∃ k : Col.χ, eχ k = m then
      let k₀ := Classical.choose hex_k
      have hk₀ : eχ k₀ = m := Classical.choose_spec hex_k
      let s₀ := Classical.choose (hstep_single m ih.1 k₀ hk₀)
      have hs₀_pw : ∀ k' (hk' : eχ k' < m), PairwisePartnerProp_c7 orient (ih.1 k' hk') s₀ :=
        Classical.choose_spec (hstep_single m ih.1 k₀ hk₀)
      let f_next : ∀ k : Col.χ, eχ k < m + 1 →
          SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k :=
        fun k hk => if hlt : eχ k < m then ih.1 k hlt
          else cast (congrArg (SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign)
            (eχ.injective (by omega : eχ k₀ = eχ k))) s₀
      ⟨f_next, fun k₁ k₂ h₁ h₂ hne => by
        by_cases h1lt : eχ k₁ < m
        · by_cases h2lt : eχ k₂ < m
          · dsimp only [f_next]; rw [dite_eq_left h1lt, dite_eq_left h2lt]; exact ih.2 k₁ k₂ h1lt h2lt hne
          · have hk2 : k₂ = k₀ := eχ.injective (by omega)
            subst hk2
            dsimp only [f_next]; rw [dite_eq_left h1lt, dite_eq_right h2lt]
            simpa using hs₀_pw k₁ h1lt
        · have hk1 : k₁ = k₀ := eχ.injective (by omega)
          subst hk1
          have h2lt : eχ k₂ < m := by
            have hne_e : eχ k₂ ≠ eχ k₀ := fun h => hne (eχ.injective h).symm
            omega
          dsimp only [f_next]; rw [dite_eq_right h1lt, dite_eq_left h2lt]
          simpa using (hs₀_pw k₂ h2lt).symm⟩
    else
      ⟨fun k hk => ih.1 k (by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · exact hlt
          · exact (hex_k ⟨k, heq⟩).elim),
        fun k₁ k₂ h₁ h₂ hne => ih.2 k₁ k₂ _ _ hne⟩
  let hrec : ∀ n : ℕ, StepObj n :=
    Nat.rec ⟨fun _ hk => (Nat.not_lt_zero _ hk).elim, fun _ _ h₁ => (Nat.not_lt_zero _ h₁).elim⟩ stepFn
  -- Coherence of `hrec` across levels `n₁ ≤ n₂`
  have hrec_step : ∀ (m : ℕ) (k : Col.χ) (hk : eχ k < m),
      (hrec (m + 1)).1 k (Nat.lt_succ_of_lt hk) = (hrec m).1 k hk := by
    intro m k hk
    change (stepFn m (hrec m)).1 k (Nat.lt_succ_of_lt hk) = (hrec m).1 k hk
    by_cases hex_k : ∃ k' : Col.χ, eχ k' = m
    · simp only [stepFn, dite_eq_left hex_k, dite_eq_left hk]
    · simp only [stepFn, dite_eq_right hex_k]
  have hrec_le : ∀ {m n : ℕ} (hmn : m ≤ n) (k : Col.χ) (hk : eχ k < m),
      (hrec n).1 k (hk.trans_le hmn) = (hrec m).1 k hk := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step r hmr ih =>
      intro k hk
      exact (hrec_step r k (hk.trans_le hmr)).trans (ih k hk)
  let S_all (k : Col.χ) : SinglePartnerState_c7 orient D Col discCInf U_car poleDisk targetSign targetFrameSign k :=
    (hrec (eχ k + 1)).1 k (Nat.lt_succ_self _)
  have hpw_all : ∀ k₁ k₂ : Col.χ, k₁ ≠ k₂ → PairwisePartnerProp_c7 orient (S_all k₁) (S_all k₂) := by
    intro k₁ k₂ hne
    let N := max (eχ k₁ + 1) (eχ k₂ + 1)
    have h1 : S_all k₁ = (hrec N).1 k₁ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) :=
      (hrec_le (le_max_left _ _) k₁ (Nat.lt_succ_self _)).symm
    have h2 : S_all k₂ = (hrec N).1 k₂ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) :=
      (hrec_le (le_max_right _ _) k₂ (Nat.lt_succ_self _)).symm
    rw [h1, h2]
    exact (hrec N).2 k₁ k₂ _ _ hne
  -- Step 5: Post-induction quantitative Möbius zone bound `δ_zone k ∈ (0, 1]` covering ALL intersections!
  have hδ_zone_ex : ∀ k : Col.χ, ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      (∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ d → ∀ w : SphereS2,
        let w' : SphereS2 := ⟨mobiusBoostZ (mobiusSouthParam δ) w.1,
          mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one hδ) w⟩
        ((∃ w₂ : SphereS2, w' ≠ w₂ ∧ (S_all k).gPos.core w' = (S_all k).gPos.core w₂) ∨
         (∃ w₂ : SphereS2, (S_all k).gPos.core w' = (S_all k).gNeg.core w₂) ∨
         (∃ (l : Col.χ) (u : ClosedD2), (discCInf l).core u = (S_all k).gPos.core w') ∨
         (∃ (k' : Col.χ), k' ≠ k ∧
           ((∃ w₂ : SphereS2, (S_all k').gPos.core w₂ = (S_all k).gPos.core w') ∨
            (∃ w₂ : SphereS2, (S_all k').gNeg.core w₂ = (S_all k).gPos.core w')))) →
        -1 / 4 < w.1 2) ∧
      (∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ d → ∀ w : SphereS2,
        let w' : SphereS2 := ⟨mobiusBoostZ (-mobiusSouthParam δ) w.1,
          mobiusBoostZ_mem_sphere (by rw [abs_neg]; exact mobiusSouthParam_abs_lt_one hδ) w⟩
        ((∃ w₂ : SphereS2, w' ≠ w₂ ∧ (S_all k).gNeg.core w' = (S_all k).gNeg.core w₂) ∨
         (∃ w₂ : SphereS2, (S_all k).gPos.core w₂ = (S_all k).gNeg.core w') ∨
         (∃ (l : Col.χ) (u : ClosedD2), (discCInf l).core u = (S_all k).gNeg.core w') ∨
         (∃ (k' : Col.χ), k' ≠ k ∧
           ((∃ w₂ : SphereS2, (S_all k').gPos.core w₂ = (S_all k).gNeg.core w') ∨
            (∃ w₂ : SphereS2, (S_all k').gNeg.core w₂ = (S_all k).gNeg.core w')))) →
        w.1 2 < 1 / 4) := by
    intro k
    let S_disc_k : Set Col.χ := {l : Col.χ | (Set.range (discCInf l).core ∩ closure (U_car k)).Nonempty}
    have hSd_fin : S_disc_k.Finite := hdisc_lf.finite_nonempty_inter_compact (hU_cpt k)
    let S_oth_k : Set Col.χ := {k' : Col.χ | k' ≠ k ∧ (closure (U_car k') ∩ closure (U_car k)).Nonempty}
    have hSo_fin : S_oth_k.Finite := (hU_lf.finite_nonempty_inter_compact (hU_cpt k)).subset fun _ h => h.2
    let BadP : Set SphereS2 :=
      (Prod.fst '' {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (S_all k).gPos.core q.1 = (S_all k).gPos.core q.2}) ∪
      (Prod.fst '' {q : SphereS2 × SphereS2 | (S_all k).gPos.core q.1 = (S_all k).gNeg.core q.2}) ∪
      (⋃ l ∈ S_disc_k, Prod.snd '' {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (S_all k).gPos.core q.2}) ∪
      (⋃ k' ∈ S_oth_k, (Prod.snd '' {q : SphereS2 × SphereS2 | (S_all k').gPos.core q.1 = (S_all k).gPos.core q.2}) ∪
                        (Prod.snd '' {q : SphereS2 × SphereS2 | (S_all k').gNeg.core q.1 = (S_all k).gPos.core q.2}))
    let BadN_raw : Set SphereS2 :=
      (Prod.fst '' {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (S_all k).gNeg.core q.1 = (S_all k).gNeg.core q.2}) ∪
      (Prod.snd '' {q : SphereS2 × SphereS2 | (S_all k).gPos.core q.1 = (S_all k).gNeg.core q.2}) ∪
      (⋃ l ∈ S_disc_k, Prod.snd '' {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (S_all k).gNeg.core q.2}) ∪
      (⋃ k' ∈ S_oth_k, (Prod.snd '' {q : SphereS2 × SphereS2 | (S_all k').gPos.core q.1 = (S_all k).gNeg.core q.2}) ∪
                        (Prod.snd '' {q : SphereS2 × SphereS2 | (S_all k').gNeg.core q.1 = (S_all k).gNeg.core q.2}))
    let BadAll : Set SphereS2 := BadP ∪ (reflectZSphereS2 '' BadN_raw)
    have hBadP_fin : BadP.Finite :=
      (((S_all k).hfin_PP.image Prod.fst).union ((S_all k).hfin_PN.image Prod.fst)).union
        (hSd_fin.biUnion fun l _ => ((S_all k).disc_gP_fin l).image Prod.snd) |>.union
        (hSo_fin.biUnion fun k' hk' =>
          ((hpw_all k' k hk'.1).choose.image Prod.snd).union
          ((hpw_all k' k hk'.1).choose_spec.choose_spec.choose.image Prod.snd))
    have hBadN_fin : BadN_raw.Finite :=
      (((S_all k).hfin_NN.image Prod.fst).union ((S_all k).hfin_PN.image Prod.snd)).union
        (hSd_fin.biUnion fun l _ => ((S_all k).disc_gN_fin l).image Prod.snd) |>.union
        (hSo_fin.biUnion fun k' hk' =>
          ((hpw_all k' k hk'.1).choose_spec.choose.image Prod.snd).union
          ((hpw_all k' k hk'.1).choose_spec.choose_spec.choose_spec.choose.image Prod.snd))
    have hBadAll_fin : BadAll.Finite := hBadP_fin.union (hBadN_fin.image reflectZSphereS2)
    have hsp_not_BadP : southPoleS2 ∉ BadP := by
      have hv1_in_Osph : (S_all k).gPos.core southPoleS2 ∈ Osph :=
        mem_iUnion.mpr ⟨Sum.inr (Col.pairY k), ((S_all k).hpole_att _).1⟩
      have hv1_in_pd : (S_all k).gPos.core southPoleS2 ∈ poleDisk k :=
        (S_all k).hpole_sub ⟨_, rfl⟩
      rintro (((⟨q, ⟨hne, hq⟩, hfst⟩ | ⟨q, hq, hfst⟩) | hD) | hO)
      · have hq1 : q.1 = southPoleS2 := hfst
        rw [hq1] at hq
        exact (S_all k).hOsph q.2 _ (fun h => hne (hq1.trans h.symm)) (hq ▸ hv1_in_Osph)
      · change (S_all k).gPos.core q.1 = (S_all k).gNeg.core q.2 at hq
        have hq1 : q.1 = southPoleS2 := hfst
        rw [hq1] at hq
        by_cases hws : reflectZSphereS2 q.2 = southPoleS2
        · change (S_all k).G₀.framing (southPoleS2, _) = (S_all k).G₀.framing (reflectZSphereS2 q.2, _) at hq
          rw [hws] at hq
          have hv_eq := congrArg Subtype.val ((S_all k).hpole_inj hq)
          change (S_all k).v₁ + (S_all k).r₀ • (0 : Euc 2) = (S_all k).v₂ + (S_all k).r₀ • reflectV0Euc2CLE 0 at hv_eq
          rw [reflectV0Euc2CLE_zero, smul_zero, add_zero, add_zero] at hv_eq
          exact (S_all k).hv_ne hv_eq
        · exact (S_all k).hOsph (reflectZSphereS2 q.2) _ hws (hq ▸ hv1_in_Osph)
      · rcases mem_iUnion₂.mp hD with ⟨l, _, q, hq, hsnd⟩
        change (discCInf l).core q.1 = (S_all k).gPos.core q.2 at hq
        have hq2 : q.2 = southPoleS2 := hsnd; rw [hq2] at hq
        exact hdisc_avoid_Osph l q.1 (hq.symm ▸ hv1_in_Osph)
      · rcases mem_iUnion₂.mp hO with ⟨k', hk', ⟨q, hq, hsnd⟩ | ⟨q, hq, hsnd⟩⟩
        · change (S_all k').gPos.core q.1 = (S_all k).gPos.core q.2 at hq
          have hq2 : q.2 = southPoleS2 := hsnd; rw [hq2] at hq
          by_cases hws : q.1 = southPoleS2
          · rw [hws] at hq
            exact Set.disjoint_left.mp (hg_pw_sp hk'.1) ((S_all k').hpole_sub ⟨_, rfl⟩) (hq ▸ hv1_in_pd)
          · exact (S_all k').hOsph q.1 _ hws (hq.symm ▸ hv1_in_Osph)
        · change (S_all k').gNeg.core q.1 = (S_all k).gPos.core q.2 at hq
          have hq2 : q.2 = southPoleS2 := hsnd; rw [hq2] at hq
          by_cases hws : reflectZSphereS2 q.1 = southPoleS2
          · have hmem' : (S_all k').gNeg.core q.1 ∈ poleDisk k' := by
              change (S_all k').G₀.framing (reflectZSphereS2 q.1, _) ∈ poleDisk k'
              rw [hws]; exact (S_all k').hpole_sub ⟨_, rfl⟩
            exact Set.disjoint_left.mp (hg_pw_sp hk'.1) hmem' (hq ▸ hv1_in_pd)
          · exact (S_all k').hOsph (reflectZSphereS2 q.1) _ hws (hq.symm ▸ hv1_in_Osph)
    have hnp_not_BadN : northPoleS2 ∉ BadN_raw := by
      have hrn : reflectZSphereS2 northPoleS2 = southPoleS2 := by
        apply Subtype.ext; ext i; fin_cases i <;> simp [reflectZSphereS2, reflectZEuc3CLE, northPoleS2, southPoleS2]
      have hv2_in_Osph : (S_all k).gNeg.core northPoleS2 ∈ Osph := by
        change (S_all k).G₀.framing (reflectZSphereS2 northPoleS2, _) ∈ Osph
        rw [hrn]; exact mem_iUnion.mpr ⟨Sum.inr (Col.pairY k), ((S_all k).hpole_att _).1⟩
      have hv2_in_pd : (S_all k).gNeg.core northPoleS2 ∈ poleDisk k := by
        change (S_all k).G₀.framing (reflectZSphereS2 northPoleS2, _) ∈ poleDisk k
        rw [hrn]; exact (S_all k).hpole_sub ⟨_, rfl⟩
      rintro (((⟨q, ⟨hne, hq⟩, hfst⟩ | ⟨q, hq, hsnd⟩) | hD) | hO)
      · have hq1 : q.1 = northPoleS2 := hfst; rw [hq1] at hq
        have hws : reflectZSphereS2 q.2 ≠ southPoleS2 := fun h => hne (hq1.trans (reflectZSphereS2.injective (hrn.trans h.symm)))
        exact (S_all k).hOsph (reflectZSphereS2 q.2) _ hws (hq ▸ hv2_in_Osph)
      · change (S_all k).gPos.core q.1 = (S_all k).gNeg.core q.2 at hq
        have hq2 : q.2 = northPoleS2 := hsnd; rw [hq2] at hq
        by_cases hws : q.1 = southPoleS2
        · change (S_all k).G₀.framing (q.1, _) = (S_all k).G₀.framing (reflectZSphereS2 northPoleS2, _) at hq
          rw [hws, hrn] at hq
          have hv_eq := congrArg Subtype.val ((S_all k).hpole_inj hq)
          change (S_all k).v₁ + (S_all k).r₀ • (0 : Euc 2) = (S_all k).v₂ + (S_all k).r₀ • reflectV0Euc2CLE 0 at hv_eq
          rw [reflectV0Euc2CLE_zero, smul_zero, add_zero, add_zero] at hv_eq
          exact (S_all k).hv_ne hv_eq
        · exact (S_all k).hOsph q.1 _ hws (hq.symm ▸ hv2_in_Osph)
      · rcases mem_iUnion₂.mp hD with ⟨l, _, q, hq, hsnd⟩
        change (discCInf l).core q.1 = (S_all k).gNeg.core q.2 at hq
        have hq2 : q.2 = northPoleS2 := hsnd; rw [hq2] at hq
        exact hdisc_avoid_Osph l q.1 (hq.symm ▸ hv2_in_Osph)
      · rcases mem_iUnion₂.mp hO with ⟨k', hk', ⟨q, hq, hsnd⟩ | ⟨q, hq, hsnd⟩⟩
        · change (S_all k').gPos.core q.1 = (S_all k).gNeg.core q.2 at hq
          have hq2 : q.2 = northPoleS2 := hsnd; rw [hq2] at hq
          by_cases hws : q.1 = southPoleS2
          · rw [hws] at hq
            exact Set.disjoint_left.mp (hg_pw_sp hk'.1) ((S_all k').hpole_sub ⟨_, rfl⟩) (hq ▸ hv2_in_pd)
          · exact (S_all k').hOsph q.1 _ hws (hq.symm ▸ hv2_in_Osph)
        · change (S_all k').gNeg.core q.1 = (S_all k).gNeg.core q.2 at hq
          have hq2 : q.2 = northPoleS2 := hsnd; rw [hq2] at hq
          by_cases hws : reflectZSphereS2 q.1 = southPoleS2
          · have hmem' : (S_all k').gNeg.core q.1 ∈ poleDisk k' := by
              change (S_all k').G₀.framing (reflectZSphereS2 q.1, _) ∈ poleDisk k'
              rw [hws]; exact (S_all k').hpole_sub ⟨_, rfl⟩
            exact Set.disjoint_left.mp (hg_pw_sp hk'.1) hmem' (hq ▸ hv2_in_pd)
          · exact (S_all k').hOsph (reflectZSphereS2 q.1) _ hws (hq.symm ▸ hv2_in_Osph)
    have hsp_not_BadAll : southPoleS2 ∉ BadAll := by
      rintro (hP | ⟨y, hy, heq⟩)
      · exact hsp_not_BadP hP
      · have hyn : y = northPoleS2 := by
          have hrn : reflectZSphereS2 northPoleS2 = southPoleS2 := by
            apply Subtype.ext; ext i; fin_cases i <;> simp [reflectZSphereS2, reflectZEuc3CLE, northPoleS2, southPoleS2]
          exact reflectZSphereS2.injective (heq.trans hrn.symm)
        exact hnp_not_BadN (hyn ▸ hy)
    obtain ⟨d, hd_pos, hd_le1, hd_zone⟩ := exists_delta_zone_of_finite_c7 hBadAll_fin hsp_not_BadAll
    refine ⟨d, hd_pos, hd_le1, fun δ hδ hδle w hw => ?_, fun δ hδ hδle w hw => ?_⟩
    · apply hd_zone δ hδ hδle w
      apply Or.inl
      let w' : SphereS2 := ⟨mobiusBoostZ (mobiusSouthParam δ) w.1,
        mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one hδ) w⟩
      have hP_in_U : (S_all k).gPos.core w' ∈ closure (U_car k) :=
        subset_closure ((S_all k).hU (((S_all k).G₀.shiftFrame_range_subset _ _ _ _)
          ((S_all k).gPos.range_core_subset ⟨w', rfl⟩)))
      rcases hw with ⟨w₂, hne, hq⟩ | ⟨w₂, hq⟩ | ⟨l, u, hq⟩ | ⟨k', hk', ⟨w₂, hq⟩ | ⟨w₂, hq⟩⟩
      · exact Or.inl (Or.inl (Or.inl ⟨(w', w₂), ⟨hne, hq⟩, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨(w', w₂), hq, rfl⟩))
      · have hl : l ∈ S_disc_k := ⟨(discCInf l).core u, ⟨u, rfl⟩, hq ▸ hP_in_U⟩
        exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨l, hl, (u, w'), hq, rfl⟩))
      · have hk'_in : k' ∈ S_oth_k := ⟨hk', (S_all k').gPos.core w₂,
          subset_closure ((S_all k').hU (((S_all k').G₀.shiftFrame_range_subset _ _ _ _)
            ((S_all k').gPos.range_core_subset ⟨w₂, rfl⟩))), hq ▸ hP_in_U⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨k', hk'_in, Or.inl ⟨(w₂, w'), hq, rfl⟩⟩)
      · have hk'_in : k' ∈ S_oth_k := ⟨hk', (S_all k').gNeg.core w₂,
          subset_closure ((S_all k').hU (((S_all k').G₀.shiftFrame_range_subset _ _ _ _)
            ((AnnularCInfFramedSphere.reverseOrientZ4D_range_framing _).subset
              ((S_all k').gNeg.range_core_subset ⟨w₂, rfl⟩)))), hq ▸ hP_in_U⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨k', hk'_in, Or.inr ⟨(w₂, w'), hq, rfl⟩⟩)
    · have hgt : -1 / 4 < (reflectZSphereS2 w).1 2 := by
        apply hd_zone δ hδ hδle (reflectZSphereS2 w)
        apply Or.inr
        let w' : SphereS2 := ⟨mobiusBoostZ (-mobiusSouthParam δ) w.1,
          mobiusBoostZ_mem_sphere (by rw [abs_neg]; exact mobiusSouthParam_abs_lt_one hδ) w⟩
        have hmob_ref : (⟨mobiusBoostZ (mobiusSouthParam δ) (reflectZSphereS2 w).1,
            mobiusBoostZ_mem_sphere (mobiusSouthParam_abs_lt_one hδ) (reflectZSphereS2 w)⟩ : SphereS2) =
            reflectZSphereS2 w' := Subtype.ext (mobiusBoostZ_reflectZ_c7 (mobiusSouthParam δ) w.1).symm
        rw [hmob_ref]
        refine ⟨w', ?_, rfl⟩
        have hN_in_U : (S_all k).gNeg.core w' ∈ closure (U_car k) :=
          subset_closure ((S_all k).hU (((S_all k).G₀.shiftFrame_range_subset _ _ _ _)
            ((AnnularCInfFramedSphere.reverseOrientZ4D_range_framing _).subset
              ((S_all k).gNeg.range_core_subset ⟨w', rfl⟩))))
        rcases hw with ⟨w₂, hne, hq⟩ | ⟨w₂, hq⟩ | ⟨l, u, hq⟩ | ⟨k', hk', ⟨w₂, hq⟩ | ⟨w₂, hq⟩⟩
        · exact Or.inl (Or.inl (Or.inl ⟨(w', w₂), ⟨hne, hq⟩, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨(w₂, w'), hq, rfl⟩))
        · have hl : l ∈ S_disc_k := ⟨(discCInf l).core u, ⟨u, rfl⟩, hq ▸ hN_in_U⟩
          exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨l, hl, (u, w'), hq, rfl⟩))
        · have hk'_in : k' ∈ S_oth_k := ⟨hk', (S_all k').gPos.core w₂,
            subset_closure ((S_all k').hU (((S_all k').G₀.shiftFrame_range_subset _ _ _ _)
              ((S_all k').gPos.range_core_subset ⟨w₂, rfl⟩))), hq ▸ hN_in_U⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨k', hk'_in, Or.inl ⟨(w₂, w'), hq, rfl⟩⟩)
        · have hk'_in : k' ∈ S_oth_k := ⟨hk', (S_all k').gNeg.core w₂,
            subset_closure ((S_all k').hU (((S_all k').G₀.shiftFrame_range_subset _ _ _ _)
              ((AnnularCInfFramedSphere.reverseOrientZ4D_range_framing _).subset
                ((S_all k').gNeg.range_core_subset ⟨w₂, rfl⟩)))), hq ▸ hN_in_U⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨k', hk'_in, Or.inr ⟨(w₂, w'), hq, rfl⟩⟩)
      change -1 / 4 < -w.1 2 at hgt; linarith
  choose δ_zone hδz_pos hδz_le1 hzoneP hzoneN using hδ_zone_ex
  -- Step 6: Package `Step3GenericPartnerFamily5D`!
  refine ⟨{
    G₀ := fun k => (S_all k).G₀
    v₁ := fun k => (S_all k).v₁
    v₂ := fun k => (S_all k).v₂
    r₀ := fun k => (S_all k).r₀
    hr₀ := fun k => (S_all k).hr₀
    hb₁ := fun k => (S_all k).hb₁
    hb₂ := fun k => (S_all k).hb₂
    hv_ne := fun k => (S_all k).hv_ne
    δ_zone := δ_zone
    hδ_zone_pos := hδz_pos
    hδ_zone_le1 := hδz_le1
    G₀_lf := hU_lf.subset fun k => ((S_all k).hU).trans subset_closure
    G₀_bij := fun k => (S_all k).hbij
    G₀_avoid_Ocol := fun k => (S_all k).hOcol
    G₀_avoid_Osph_off_pole := fun k => (S_all k).hOsph
    G₀_pole_in_att := fun k => (S_all k).hpole_att
    G₀_pole_inj := fun k => (S_all k).hpole_inj
    G₀_pole_pw := fun k₁ k₂ hne => (hg_pw_sp hne).mono (S_all k₁).hpole_sub (S_all k₂).hpole_sub
    G₀_frameSign := fun k => (S_all k).hfsign
    gPos_pole_hit := fun k => (S_all k).hgP_hit
    gNeg_base_pole_hit := fun k => (S_all k).hgN0_hit
    hfin_PP := fun k => (S_all k).hfin_PP
    hfin_NN := fun k => (S_all k).hfin_NN
    hfin_PN := fun k => (S_all k).hfin_PN
    htr_PP := fun k => (S_all k).htr_PP
    htr_NN := fun k => (S_all k).htr_NN
    htr_PN := fun k => (S_all k).htr_PN
    hsum_self := fun k => (S_all k).hsum_self
    disc_gP_fin := fun k₁ k₂ => (S_all k₂).disc_gP_fin k₁
    disc_gN_fin := fun k₁ k₂ => (S_all k₂).disc_gN_fin k₁
    disc_gP_tr := fun k₁ k₂ => (S_all k₂).disc_gP_tr k₁
    disc_gN_tr := fun k₁ k₂ => (S_all k₂).disc_gN_tr k₁
    disc_g_cancel := fun k₁ k₂ => (S_all k₂).disc_g_cancel k₁
    cross_PP_fin := fun k₁ k₂ hne => (hpw_all k₁ k₂ hne).choose
    cross_PN_fin := fun k₁ k₂ hne => (hpw_all k₁ k₂ hne).choose_spec.choose
    cross_NP_fin := fun k₁ k₂ hne => (hpw_all k₁ k₂ hne).choose_spec.choose_spec.choose
    cross_NN_fin := fun k₁ k₂ hne => (hpw_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose
    cross_PP_tr := fun k₁ k₂ hne => (hpw_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose_spec.1
    cross_PN_tr := fun k₁ k₂ hne => (hpw_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose_spec.2.1
    cross_NP_tr := fun k₁ k₂ hne => (hpw_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    cross_NN_tr := fun k₁ k₂ hne => (hpw_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
    cross_cancel := fun k₁ k₂ hne => (hpw_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
    zone_gP_of_mobius := hzoneP
    zone_gN_of_mobius := hzoneN }⟩

end GenericPartnerFamily

#print axioms exists_step3_orientedSeparatedPartners_c7
#print axioms exists_step3_genericPartnerFamily_c7

end Poincare4DModern.Outer
