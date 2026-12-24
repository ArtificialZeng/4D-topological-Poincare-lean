import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_NonVacuity5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FingerMoveDualsPart2_5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A6 Continuation 1, Module 1 — `S² × S²` Oriented Collar & Dual System Model

Constructs on the compact smooth 4-manifold `M = SphereS2 × SphereS2` (equipped with
`chartedSpaceS2xS2_A7`, `isManifoldS2xS2_A7`):
1. `orientS2xS2_A6 : SmoothOrientation4D (SphereS2 × SphereS2)` via the 4-chart oriented
   hemisphere atlas (`sphereS2HemispherePlus`, `sphereS2HemisphereMinusOriented`).
2. Global smooth open embedding `psiS2xS2_A6 : Euc4 → SphereS2 × SphereS2`
   (`(x₀, x₁, x₂, x₃) ↦ (σ₊(x₀, x₃), σ₊(x₁, x₂))`) and its explicit inverse `psiInvS2xS2_A6`.
3. Compactly supported smooth diffeomorphism `fingerH_A6 : Euc4 → Euc4` (`fingerHB_A6 ∘ fingerHA_A6`)
   and its global lift `fingerHM_A6 : SphereS2 × SphereS2 → SphereS2 × SphereS2` performing an
   explicit finger move of `{σ₊(4, 0)} × S²` across `S² × {σ₊(1, 0)}`.
4. Embedded annular spheres `belt_A6`, `att_A6`, singleton `SmoothOuterCollarSystem` `collar_A6`
   (`χ = ι₁ = ι₂ = Unit`), and dual systems `S_sys_A6`, `S_big_A6` via
   `exists_annularSphereCollarDualSystem_pair_of_geometricDuals`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal ContinuousMap ContDiff Manifold BigOperators RealInnerProductSpace

section S2xS2CollarModelA6

private local instance instChartedSpaceS2xS2_A6 : ChartedSpace Euc4 (SphereS2 × SphereS2) :=
  chartedSpaceS2xS2_A7

private local instance instIsManifoldS2xS2_A6 : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) :=
  isManifoldS2xS2_A7

/-! ## Section 1 — Oriented 4-Chart Hemisphere Atlas & `SmoothOrientation4D (SphereS2 × SphereS2)` -/

private def hemiFwdA6 (isPlus : Bool) (u : Euc 2) : Euc 3 :=
  if isPlus then sphereS2HemispherePlus u else sphereS2HemisphereMinusOriented u

private lemma hemiFwdA6_mem_sphere (isPlus : Bool) (u : Euc 2) :
    hemiFwdA6 isPlus u ∈ SphereS2 := by
  cases isPlus
  · exact sphereS2HemisphereMinus_mem_sphere _
  · exact sphereS2HemispherePlus_mem_sphere _

private lemma contDiff_hemiFwdA6 (isPlus : Bool) : ContDiff ℝ ∞ (hemiFwdA6 isPlus) := by
  cases isPlus
  · change ContDiff ℝ ∞ (fun u : Euc 2 => sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]))
    refine contDiff_sphereS2HemisphereMinus.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_))
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
  · exact contDiff_sphereS2HemispherePlus

private def hemiInvA6 (isPlus : Bool) (y : Euc 3) : Euc 2 :=
  if isPlus then
    WithLp.toLp 2 ![y 0 / (1 + y 2), y 1 / (1 + y 2)]
  else
    WithLp.toLp 2 ![y 0 / (1 - y 2), -(y 1 / (1 - y 2))]

private def hemiPoleA6 (isPlus : Bool) : SphereS2 :=
  if isPlus then southPoleS2_A7 else Core.northPoleS2

private lemma hemiDenom_pos_A6 (isPlus : Bool) {s : SphereS2} (hs : s ≠ hemiPoleA6 isPlus) :
    (if isPlus then 1 + s.1 2 else 1 - s.1 2) > 0 := by
  have hsq : s.1 0 ^ 2 + s.1 1 ^ 2 + s.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp s.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hle : |s.1 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s.1 0), sq_nonneg (s.1 1)]
  cases isPlus
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : s.1 2 ≠ 1 := by
      intro h1
      have h0 : s.1 0 = 0 := by nlinarith [sq_nonneg (s.1 1)]
      have h1' : s.1 1 = 0 := by nlinarith [sq_nonneg (s.1 0)]
      exact hs (Subtype.ext (by ext i; fin_cases i <;> simp [hemiPoleA6, Core.northPoleS2, h0, h1', h1]))
    have h2le : s.1 2 ≤ 1 := (abs_le.mp hle).2
    exact lt_of_le_of_ne (by linarith) (fun h => hne (by linarith))
  · simp only [↓reduceIte]
    have hne : s.1 2 ≠ -1 := by
      intro hm1
      have h0 : s.1 0 = 0 := by nlinarith [sq_nonneg (s.1 1)]
      have h1' : s.1 1 = 0 := by nlinarith [sq_nonneg (s.1 0)]
      exact hs (Subtype.ext (by
        ext i; fin_cases i
        · simp [hemiPoleA6, southPoleS2_A7, Core.northPoleS2, h0]
        · simp [hemiPoleA6, southPoleS2_A7, Core.northPoleS2, h1']
        · simp [hemiPoleA6, southPoleS2_A7, Core.northPoleS2, hm1]))
    have h2ge : -1 ≤ s.1 2 := (abs_le.mp hle).1
    exact lt_of_le_of_ne (by linarith) (fun h => hne (by linarith))

private lemma hemiFwdA6_ne_pole (isPlus : Bool) (u : Euc 2) :
    (⟨hemiFwdA6 isPlus u, hemiFwdA6_mem_sphere isPlus u⟩ : SphereS2) ≠ hemiPoleA6 isPlus := by
  have hst : 0 < stereoDenom u := by unfold stereoDenom; positivity
  cases isPlus
  · intro h
    have h2 := congrArg (fun s : SphereS2 => s.1 2) h
    change (u 0 ^ 2 + (-u 1) ^ 2 - 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2) = 1 at h2
    have hd : 0 < 1 + u 0 ^ 2 + (-u 1) ^ 2 := by positivity
    rw [div_eq_iff hd.ne'] at h2; linarith
  · intro h
    have h2 := congrArg (fun s : SphereS2 => s.1 2) h
    change (1 - u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2) = -1 at h2
    have hd : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
    rw [div_eq_iff hd.ne'] at h2; linarith

private lemma hemiInvA6_hemiFwdA6 (isPlus : Bool) (u : Euc 2) :
    hemiInvA6 isPlus (hemiFwdA6 isPlus u) = u := by
  cases isPlus
  · have hd : 0 < 1 + u 0 ^ 2 + (-u 1) ^ 2 := by positivity
    have h1z : 1 - sphereS2HemisphereMinusOriented u 2 = 2 / (1 + u 0 ^ 2 + (-u 1) ^ 2) := by
      change 1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2) = 2 / (1 + u 0 ^ 2 + (-u 1) ^ 2)
      field_simp [hd.ne']; ring
    ext i; fin_cases i
    · change sphereS2HemisphereMinusOriented u 0 / (1 - sphereS2HemisphereMinusOriented u 2) = u 0
      rw [h1z]
      change (2 * u 0 / (1 + u 0 ^ 2 + (-u 1) ^ 2)) / (2 / (1 + u 0 ^ 2 + (-u 1) ^ 2)) = u 0
      field_simp [hd.ne']
    · change -(sphereS2HemisphereMinusOriented u 1 / (1 - sphereS2HemisphereMinusOriented u 2)) = u 1
      rw [h1z]
      change -((2 * (-u 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2)) / (2 / (1 + u 0 ^ 2 + (-u 1) ^ 2))) = u 1
      field_simp [hd.ne']
  · have hd : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
    have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / (1 + u 0 ^ 2 + u 1 ^ 2) := by
      change 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2) = 2 / (1 + u 0 ^ 2 + u 1 ^ 2)
      field_simp [hd.ne']; ring
    ext i; fin_cases i
    · change sphereS2HemispherePlus u 0 / (1 + sphereS2HemispherePlus u 2) = u 0
      rw [h1z]
      change (2 * u 0 / (1 + u 0 ^ 2 + u 1 ^ 2)) / (2 / (1 + u 0 ^ 2 + u 1 ^ 2)) = u 0
      field_simp [hd.ne']
    · change sphereS2HemispherePlus u 1 / (1 + sphereS2HemispherePlus u 2) = u 1
      rw [h1z]
      change (2 * u 1 / (1 + u 0 ^ 2 + u 1 ^ 2)) / (2 / (1 + u 0 ^ 2 + u 1 ^ 2)) = u 1
      field_simp [hd.ne']

private lemma hemiFwdA6_hemiInvA6 (isPlus : Bool) {s : SphereS2} (hs : s ≠ hemiPoleA6 isPlus) :
    hemiFwdA6 isPlus (hemiInvA6 isPlus s.1) = s.1 := by
  have hsq : s.1 0 ^ 2 + s.1 1 ^ 2 + s.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp s.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hden := hemiDenom_pos_A6 isPlus hs
  cases isPlus
  · dsimp only at hden
    have hd : 1 - s.1 2 ≠ 0 := hden.ne'
    have hst : 1 + (s.1 0 / (1 - s.1 2)) ^ 2 + (- -(s.1 1 / (1 - s.1 2))) ^ 2 = 2 / (1 - s.1 2) := by
      field_simp [hd]; nlinarith [hsq]
    ext i; fin_cases i
    · change 2 * (s.1 0 / (1 - s.1 2)) / (1 + (s.1 0 / (1 - s.1 2)) ^ 2 + (- -(s.1 1 / (1 - s.1 2))) ^ 2) = s.1 0
      rw [hst]; field_simp [hd]
    · change 2 * (- -(s.1 1 / (1 - s.1 2))) / (1 + (s.1 0 / (1 - s.1 2)) ^ 2 + (- -(s.1 1 / (1 - s.1 2))) ^ 2) = s.1 1
      rw [hst]; field_simp [hd]
    · change ((s.1 0 / (1 - s.1 2)) ^ 2 + (- -(s.1 1 / (1 - s.1 2))) ^ 2 - 1) /
        (1 + (s.1 0 / (1 - s.1 2)) ^ 2 + (- -(s.1 1 / (1 - s.1 2))) ^ 2) = s.1 2
      rw [hst]; field_simp [hd]; nlinarith [hsq]
  · dsimp only at hden
    have hd : 1 + s.1 2 ≠ 0 := hden.ne'
    have hst : 1 + (s.1 0 / (1 + s.1 2)) ^ 2 + (s.1 1 / (1 + s.1 2)) ^ 2 = 2 / (1 + s.1 2) := by
      field_simp [hd]; nlinarith [hsq]
    ext i; fin_cases i
    · change 2 * (s.1 0 / (1 + s.1 2)) / (1 + (s.1 0 / (1 + s.1 2)) ^ 2 + (s.1 1 / (1 + s.1 2)) ^ 2) = s.1 0
      rw [hst]; field_simp [hd]
    · change 2 * (s.1 1 / (1 + s.1 2)) / (1 + (s.1 0 / (1 + s.1 2)) ^ 2 + (s.1 1 / (1 + s.1 2)) ^ 2) = s.1 1
      rw [hst]; field_simp [hd]
    · change (1 - (s.1 0 / (1 + s.1 2)) ^ 2 - (s.1 1 / (1 + s.1 2)) ^ 2) /
        (1 + (s.1 0 / (1 + s.1 2)) ^ 2 + (s.1 1 / (1 + s.1 2)) ^ 2) = s.1 2
      rw [hst]; field_simp [hd]; nlinarith [hsq]

private lemma contDiffAt_hemiInvA6 (isPlus : Bool) {y : Euc 3}
    (hy : (if isPlus then 1 + y 2 else 1 - y 2) ≠ 0) :
    ContDiffAt ℝ ∞ (hemiInvA6 isPlus) y := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z : Euc 3 => z j) y := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  cases isPlus
  · dsimp only at hy
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp y
      (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hc 0).div (contDiffAt_const.sub (hc 2)) hy
    · exact ((hc 1).div (contDiffAt_const.sub (hc 2)) hy).neg
  · dsimp only at hy
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp y
      (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hc 0).div (contDiffAt_const.add (hc 2)) hy
    · exact (hc 1).div (contDiffAt_const.add (hc 2)) hy

private def hemiChartA6 (isPlus : Bool) : OpenPartialHomeomorph SphereS2 (Euc 2) where
  toFun := fun s => hemiInvA6 isPlus s.1
  invFun := fun u => ⟨hemiFwdA6 isPlus u, hemiFwdA6_mem_sphere isPlus u⟩
  source := {s : SphereS2 | s ≠ hemiPoleA6 isPlus}
  target := Set.univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun u _ => hemiFwdA6_ne_pole isPlus u
  left_inv' := fun s hs => Subtype.ext (hemiFwdA6_hemiInvA6 isPlus hs)
  right_inv' := fun u _ => hemiInvA6_hemiFwdA6 isPlus u
  open_source := isOpen_ne
  open_target := isOpen_univ
  continuousOn_toFun := fun s hs => by
    have hcd := contDiffAt_hemiInvA6 isPlus (hemiDenom_pos_A6 isPlus hs).ne'
    exact (hcd.continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun :=
    (Continuous.subtype_mk (contDiff_hemiFwdA6 isPlus).continuous _).continuousOn

def euc2ProdCLE_A6 : (Euc 2 × Euc 2) ≃L[ℝ] Euc4 :=
  ({ toFun := euc2ProdToEuc4
     invFun := euc4ToEuc2Prod
     left_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     right_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
     map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } :
    (Euc 2 × Euc 2) ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv

/-- Explicit oriented smooth hemisphere chart on `SphereS2 × SphereS2` (`a, b : Bool`). -/
def s2xS2OrientChart_A6 (a b : Bool) : OpenPartialHomeomorph (SphereS2 × SphereS2) Euc4 :=
  ((hemiChartA6 a).prod (hemiChartA6 b)).transHomeomorph euc2ProdCLE_A6.toHomeomorph

lemma s2xS2OrientChart_A6_mem_maximalAtlas (a b : Bool) :
    s2xS2OrientChart_A6 a b ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := by
  let e := s2xS2OrientChart_A6 a b
  refine e.mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · rw [contMDiffOn_iff]
    refine ⟨e.continuousOn, fun p _ => ?_⟩
    simp only [mfld_simps]
    intro z hz
    have hsrc : (chartAt Euc4 p).symm z ∈ e.source := hz.2
    have hp1 : ((chartAt Euc4 p).symm z).1 ≠ hemiPoleA6 a := hsrc.1
    have hp2 : ((chartAt Euc4 p).symm z).2 ≠ hemiPoleA6 b := hsrc.2
    have : Fact (Module.finrank ℝ Euc3 = 2 + 1) := ⟨by simp [Euc3]⟩
    let U₁ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere (-p.1))).repr
    let U₂ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
      (ne_zero_of_mem_unit_sphere (-p.2))).repr
    have hinv1 : ContDiff ℝ ∞ (fun w : Euc4 =>
        stereoInvFunAux (-p.1 : Euc 3) ((U₁.symm (euc4ToEuc2Prod w).1 : (ℝ ∙ (-p.1 : Euc 3))ᗮ) : Euc 3)) :=
      (contDiff_stereoInvFunAux (m := ∞)).comp
        ((ℝ ∙ (-p.1 : Euc 3))ᗮ.subtypeL.contDiff.comp
          (U₁.symm.contDiff.comp (contDiff_fst.comp euc2ProdCLE_A6.symm.contDiff)))
    have hinv2 : ContDiff ℝ ∞ (fun w : Euc4 =>
        stereoInvFunAux (-p.2 : Euc 3) ((U₂.symm (euc4ToEuc2Prod w).2 : (ℝ ∙ (-p.2 : Euc 3))ᗮ) : Euc 3)) :=
      (contDiff_stereoInvFunAux (m := ∞)).comp
        ((ℝ ∙ (-p.2 : Euc 3))ᗮ.subtypeL.contDiff.comp
          (U₂.symm.contDiff.comp (contDiff_snd.comp euc2ProdCLE_A6.symm.contDiff)))
    have hinv1_eq : (fun w : Euc4 => (((chartAt Euc4 p).symm w).1 : Euc 3)) =
        fun w : Euc4 => stereoInvFunAux (-p.1 : Euc 3)
          ((U₁.symm (euc4ToEuc2Prod w).1 : (ℝ ∙ (-p.1 : Euc 3))ᗮ) : Euc 3) := rfl
    have hinv2_eq : (fun w : Euc4 => (((chartAt Euc4 p).symm w).2 : Euc 3)) =
        fun w : Euc4 => stereoInvFunAux (-p.2 : Euc 3)
          ((U₂.symm (euc4ToEuc2Prod w).2 : (ℝ ∙ (-p.2 : Euc 3))ᗮ) : Euc 3) := rfl
    have hcd1 : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        hemiInvA6 a (((chartAt Euc4 p).symm w).1.1)) z := by
      have hden := (hemiDenom_pos_A6 a hp1).ne'
      have hz1 : (((chartAt Euc4 p).symm z).1 : Euc 3) =
          stereoInvFunAux (-p.1 : Euc 3) ((U₁.symm (euc4ToEuc2Prod z).1 : (ℝ ∙ (-p.1 : Euc 3))ᗮ) : Euc 3) := rfl
      rw [hz1] at hden
      change ContDiffAt ℝ ∞ (hemiInvA6 a ∘ fun w : Euc4 => (((chartAt Euc4 p).symm w).1 : Euc 3)) z
      rw [hinv1_eq]
      exact (contDiffAt_hemiInvA6 a hden).comp z hinv1.contDiffAt
    have hcd2 : ContDiffAt ℝ ∞ (fun w : Euc4 =>
        hemiInvA6 b (((chartAt Euc4 p).symm w).2.1)) z := by
      have hden := (hemiDenom_pos_A6 b hp2).ne'
      have hz2 : (((chartAt Euc4 p).symm z).2 : Euc 3) =
          stereoInvFunAux (-p.2 : Euc 3) ((U₂.symm (euc4ToEuc2Prod z).2 : (ℝ ∙ (-p.2 : Euc 3))ᗮ) : Euc 3) := rfl
      rw [hz2] at hden
      change ContDiffAt ℝ ∞ (hemiInvA6 b ∘ fun w : Euc4 => (((chartAt Euc4 p).symm w).2 : Euc 3)) z
      rw [hinv2_eq]
      exact (contDiffAt_hemiInvA6 b hden).comp z hinv2.contDiffAt
    exact (euc2ProdCLE_A6.contDiff.contDiffAt.comp z (hcd1.prodMk hcd2)).contDiffWithinAt
  · exact contMDiffOn_S2xS2_of_euc3_A7
      ((contDiff_hemiFwdA6 a).comp (contDiff_fst.comp euc2ProdCLE_A6.symm.contDiff)).contDiffOn
      ((contDiff_hemiFwdA6 b).comp (contDiff_snd.comp euc2ProdCLE_A6.symm.contDiff)).contDiffOn
      (fun z _ => hemiFwdA6_mem_sphere a (euc4ToEuc2Prod z).1)
      (fun z _ => hemiFwdA6_mem_sphere b (euc4ToEuc2Prod z).2)
      e.symm (fun _ _ => ⟨rfl, rfl⟩)

private lemma hemi_transition_det_pos_A6 (a c : Bool) {u : Euc 2}
    (hu : (⟨hemiFwdA6 a u, hemiFwdA6_mem_sphere a u⟩ : SphereS2) ≠ hemiPoleA6 c) :
    0 < LinearMap.det (fderiv ℝ (fun w : Euc 2 => hemiInvA6 c (hemiFwdA6 a w)) u).toLinearMap := by
  by_cases hac : c = a
  · subst hac
    have heq : (fun w : Euc 2 => hemiInvA6 c (hemiFwdA6 c w)) = id := funext (hemiInvA6_hemiFwdA6 c)
    rw [heq, fderiv_id]; simp
  · have hneq0 : u ≠ 0 := by
      intro h0; subst h0
      cases a <;> cases c
      · exact hac rfl
      · apply hu; apply Subtype.ext; ext i; fin_cases i
        · change 2 * (0 : ℝ) / (1 + 0 ^ 2 + (-0) ^ 2) = -(0 : ℝ); norm_num
        · change 2 * (-(0 : ℝ)) / (1 + 0 ^ 2 + (-0) ^ 2) = -(0 : ℝ); norm_num
        · change ((0 : ℝ) ^ 2 + (-0) ^ 2 - 1) / (1 + 0 ^ 2 + (-0) ^ 2) = -(1 : ℝ); norm_num
      · apply hu; apply Subtype.ext; ext i; fin_cases i
        · change 2 * (0 : ℝ) / (1 + 0 ^ 2 + 0 ^ 2) = 0; norm_num
        · change 2 * (0 : ℝ) / (1 + 0 ^ 2 + 0 ^ 2) = 0; norm_num
        · change (1 - (0 : ℝ) ^ 2 - 0 ^ 2) / (1 + 0 ^ 2 + 0 ^ 2) = 1; norm_num
      · exact hac rfl
    have hr2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      have hp : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hneq0)
      linarith
    -- On `w ≠ 0`, both transitions (`Plus ↔ MinusOriented`) equal `(w₀/(w₀²+w₁²), -w₁/(w₀²+w₁²))`!
    let invF : Euc 2 → Euc 2 := fun w =>
      WithLp.toLp 2 ![w 0 / (w 0 ^ 2 + w 1 ^ 2), -(w 1 / (w 0 ^ 2 + w 1 ^ 2))]
    have hev : (fun w : Euc 2 => hemiInvA6 c (hemiFwdA6 a w)) =ᶠ[𝓝 u] invF := by
      filter_upwards [isOpen_ne.mem_nhds hneq0] with w hw
      have hwr : 0 < w 0 ^ 2 + w 1 ^ 2 := by
        have h := EuclideanSpace.norm_sq_eq w
        rw [Fin.sum_univ_two] at h
        simp only [Real.norm_eq_abs, sq_abs] at h
        linarith [sq_pos_of_pos (norm_pos_iff.mpr (Set.mem_ofPred_eq.mp hw))]
      cases a <;> cases c
      · exact (hac rfl).elim
      · have hst : 0 < 1 + w 0 ^ 2 + (-w 1) ^ 2 := by positivity
        have h1z : 1 + sphereS2HemisphereMinusOriented w 2 = 2 * (w 0 ^ 2 + w 1 ^ 2) / (1 + w 0 ^ 2 + (-w 1) ^ 2) := by
          change 1 + (w 0 ^ 2 + (-w 1) ^ 2 - 1) / (1 + w 0 ^ 2 + (-w 1) ^ 2) = _
          field_simp [hst.ne']; ring
        ext i; fin_cases i
        · change sphereS2HemisphereMinusOriented w 0 / (1 + sphereS2HemisphereMinusOriented w 2) = _
          rw [h1z]
          change (2 * w 0 / (1 + w 0 ^ 2 + (-w 1) ^ 2)) / _ = w 0 / (w 0 ^ 2 + w 1 ^ 2)
          field_simp [hst.ne', hwr.ne']
        · change sphereS2HemisphereMinusOriented w 1 / (1 + sphereS2HemisphereMinusOriented w 2) = _
          rw [h1z]
          change (2 * (-w 1) / (1 + w 0 ^ 2 + (-w 1) ^ 2)) / _ = -(w 1 / (w 0 ^ 2 + w 1 ^ 2))
          field_simp [hst.ne', hwr.ne']
      · have hst : 0 < 1 + w 0 ^ 2 + w 1 ^ 2 := by positivity
        have h1z : 1 - sphereS2HemispherePlus w 2 = 2 * (w 0 ^ 2 + w 1 ^ 2) / (1 + w 0 ^ 2 + w 1 ^ 2) := by
          change 1 - (1 - w 0 ^ 2 - w 1 ^ 2) / (1 + w 0 ^ 2 + w 1 ^ 2) = _
          field_simp [hst.ne']; ring
        ext i; fin_cases i
        · change sphereS2HemispherePlus w 0 / (1 - sphereS2HemispherePlus w 2) = _
          rw [h1z]
          change (2 * w 0 / (1 + w 0 ^ 2 + w 1 ^ 2)) / _ = w 0 / (w 0 ^ 2 + w 1 ^ 2)
          field_simp [hst.ne', hwr.ne']
        · change -(sphereS2HemispherePlus w 1 / (1 - sphereS2HemispherePlus w 2)) = _
          rw [h1z]
          change -((2 * w 1 / (1 + w 0 ^ 2 + w 1 ^ 2)) / _) = -(w 1 / (w 0 ^ 2 + w 1 ^ 2))
          field_simp [hst.ne', hwr.ne']
      · exact (hac rfl).elim
    rw [hev.fderiv_eq]
    -- Compute explicit `HasFDerivAt invF L u` and its determinant `1 / (u₀² + u₁²)² > 0`!
    let r2 : ℝ := u 0 ^ 2 + u 1 ^ 2
    let e0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let e1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have he0 : HasFDerivAt (fun w : Euc 2 => w 0) e0 u := e0.hasFDerivAt
    have he1 : HasFDerivAt (fun w : Euc 2 => w 1) e1 u := e1.hasFDerivAt
    have hr2_d : HasFDerivAt (fun w : Euc 2 => w 0 ^ 2 + w 1 ^ 2)
        ((2 * u 0) • e0 + (2 * u 1) • e1) u := by
      have h0 : HasFDerivAt (fun w : Euc 2 => w 0 ^ 2) ((2 * u 0) • e0) u := by
        have hm := HasFDerivAt.mul he0 he0
        have hfn : (fun w : Euc 2 => w 0 ^ 2) = fun w => w 0 * w 0 := funext fun w => sq (w 0)
        rw [hfn]; convert hm using 1; ext v; simp [e0]; ring
      have h1 : HasFDerivAt (fun w : Euc 2 => w 1 ^ 2) ((2 * u 1) • e1) u := by
        have hm := HasFDerivAt.mul he1 he1
        have hfn : (fun w : Euc 2 => w 1 ^ 2) = fun w => w 1 * w 1 := funext fun w => sq (w 1)
        rw [hfn]; convert hm using 1; ext v; simp [e1]; ring
      exact h0.add h1
    have hinv_d : HasFDerivAt (fun w : Euc 2 => (w 0 ^ 2 + w 1 ^ 2)⁻¹)
        ((-(r2 ^ 2)⁻¹) • ((2 * u 0) • e0 + (2 * u 1) • e1)) u :=
      (hasDerivAt_inv hr2.ne').comp_hasFDerivAt u hr2_d
    have hf0 : HasFDerivAt (fun w : Euc 2 => w 0 / (w 0 ^ 2 + w 1 ^ 2))
        (((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) • e0 + (-(2 * u 0 * u 1) / r2 ^ 2) • e1) u := by
      have hd := HasFDerivAt.mul he0 hinv_d
      have hfn : (fun w : Euc 2 => w 0 / (w 0 ^ 2 + w 1 ^ 2)) = fun w => w 0 * (w 0 ^ 2 + w 1 ^ 2)⁻¹ :=
        funext fun w => div_eq_mul_inv _ _
      rw [hfn]
      convert hd using 1
      ext v
      simp [e0, e1, r2]
      field_simp [hr2.ne']; ring
    have hf1 : HasFDerivAt (fun w : Euc 2 => -(w 1 / (w 0 ^ 2 + w 1 ^ 2)))
        (((2 * u 0 * u 1) / r2 ^ 2) • e0 + ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) • e1) u := by
      have hd := HasFDerivAt.neg (HasFDerivAt.mul he1 hinv_d)
      have hfn : (fun w : Euc 2 => -(w 1 / (w 0 ^ 2 + w 1 ^ 2))) = fun w => -(w 1 * (w 0 ^ 2 + w 1 ^ 2)⁻¹) :=
        funext fun w => by rw [div_eq_mul_inv]
      rw [hfn]
      convert hd using 1
      ext v
      simp [e0, e1, r2]
      field_simp [hr2.ne']; ring
    let L0 : Euc 2 →L[ℝ] ℝ := ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) • e0 + (-(2 * u 0 * u 1) / r2 ^ 2) • e1
    let L1 : Euc 2 →L[ℝ] ℝ := ((2 * u 0 * u 1) / r2 ^ 2) • e0 + ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) • e1
    let L : Euc 2 →L[ℝ] Euc 2 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 => match i with | 0 => L0 | 1 => L1)
    have hL : HasFDerivAt invF L u := by
      have hpi : HasFDerivAt (fun w : Euc 2 => ![w 0 / (w 0 ^ 2 + w 1 ^ 2), -(w 1 / (w 0 ^ 2 + w 1 ^ 2))])
          (ContinuousLinearMap.pi fun i : Fin 2 => match i with | 0 => L0 | 1 => L1) u :=
        hasFDerivAt_pi.mpr fun i => by fin_cases i; exact hf0; exact hf1
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp u hpi
    rw [hL.fderiv]
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap 0 0 = (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2 := by
      simp [LinearMap.toMatrix_apply, b, L, L0, e0, e1]
    have h01 : LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap 0 1 = -(2 * u 0 * u 1) / r2 ^ 2 := by
      simp [LinearMap.toMatrix_apply, b, L, L0, e0, e1]
    have h10 : LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap 1 0 = (2 * u 0 * u 1) / r2 ^ 2 := by
      simp [LinearMap.toMatrix_apply, b, L, L1, e0, e1]
    have h11 : LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap 1 1 = (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2 := by
      simp [LinearMap.toMatrix_apply, b, L, L1, e0, e1]
    rw [h00, h01, h10, h11]
    have hval : (u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2 * ((u 1 ^ 2 - u 0 ^ 2) / r2 ^ 2) -
        -(2 * u 0 * u 1) / r2 ^ 2 * (2 * u 0 * u 1 / r2 ^ 2) = 1 / r2 ^ 2 := by
      dsimp only [r2]; field_simp [hr2.ne']; ring
    rw [hval]; positivity

private lemma det_euc2Prod_block_A6 (A B : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det
      (euc2ProdCLE_A6.toContinuousLinearMap.comp
        ((A.prodMap B).comp euc2ProdCLE_A6.symm.toContinuousLinearMap)).toLinearMap =
      LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap := by
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L := euc2ProdCLE_A6.toContinuousLinearMap.comp
    ((A.prodMap B).comp euc2ProdCLE_A6.symm.toContinuousLinearMap)
  rw [← LinearMap.det_toMatrix b4, ← LinearMap.det_toMatrix b2, ← LinearMap.det_toMatrix b2]
  let MA := LinearMap.toMatrix b2 b2 A.toLinearMap
  let MB := LinearMap.toMatrix b2 b2 B.toLinearMap
  let M4 := LinearMap.toMatrix b4 b4 L.toLinearMap
  have hM4_ij (i j : Fin 4) : M4 i j = (L (b4 j)) i := by simp [M4, LinearMap.toMatrix_apply, b4]
  have hMA_ij (i j : Fin 2) : MA i j = (A (b2 j)) i := by simp [MA, LinearMap.toMatrix_apply, b2]
  have hMB_ij (i j : Fin 2) : MB i j = (B (b2 j)) i := by simp [MB, LinearMap.toMatrix_apply, b2]
  have hLval : ∀ k : Fin 4,
      L (b4 k) =
        match k with
        | 0 => euc2ProdToEuc4 (A (b2 0), 0)
        | 1 => euc2ProdToEuc4 (A (b2 1), 0)
        | 2 => euc2ProdToEuc4 (0, B (b2 0))
        | 3 => euc2ProdToEuc4 (0, B (b2 1)) := by
    intro k
    change euc2ProdToEuc4 (A (euc4ToEuc2Prod (b4 k)).1, B (euc4ToEuc2Prod (b4 k)).2) = _
    fin_cases k <;> dsimp only
    · change euc2ProdToEuc4 (A (euc4ToEuc2Prod (b4 0)).1, B (euc4ToEuc2Prod (b4 0)).2) = _
      rw [show (euc4ToEuc2Prod (b4 0)).1 = b2 0 by ext m; fin_cases m <;> simp [b4, b2, euc4ToEuc2Prod],
          show (euc4ToEuc2Prod (b4 0)).2 = 0 by ext m; fin_cases m <;> simp [b4, euc4ToEuc2Prod], B.map_zero]
    · change euc2ProdToEuc4 (A (euc4ToEuc2Prod (b4 1)).1, B (euc4ToEuc2Prod (b4 1)).2) = _
      rw [show (euc4ToEuc2Prod (b4 1)).1 = b2 1 by ext m; fin_cases m <;> simp [b4, b2, euc4ToEuc2Prod],
          show (euc4ToEuc2Prod (b4 1)).2 = 0 by ext m; fin_cases m <;> simp [b4, euc4ToEuc2Prod], B.map_zero]
    · change euc2ProdToEuc4 (A (euc4ToEuc2Prod (b4 2)).1, B (euc4ToEuc2Prod (b4 2)).2) = _
      rw [show (euc4ToEuc2Prod (b4 2)).1 = 0 by ext m; fin_cases m <;> simp [b4, euc4ToEuc2Prod],
          show (euc4ToEuc2Prod (b4 2)).2 = b2 0 by ext m; fin_cases m <;> simp [b4, b2, euc4ToEuc2Prod], A.map_zero]
    · change euc2ProdToEuc4 (A (euc4ToEuc2Prod (b4 3)).1, B (euc4ToEuc2Prod (b4 3)).2) = _
      rw [show (euc4ToEuc2Prod (b4 3)).1 = 0 by ext m; fin_cases m <;> simp [b4, euc4ToEuc2Prod],
          show (euc4ToEuc2Prod (b4 3)).2 = b2 1 by ext m; fin_cases m <;> simp [b4, b2, euc4ToEuc2Prod], A.map_zero]
  have hM : M4 = !![MA 0 0, MA 0 1, 0, 0;
                    MA 1 0, MA 1 1, 0, 0;
                    0, 0, MB 0 0, MB 0 1;
                    0, 0, MB 1 0, MB 1 1] := by
    ext i j; rw [hM4_ij]; fin_cases j <;> rw [hLval] <;>
      fin_cases i <;> simp [hMA_ij, hMB_ij, euc2ProdToEuc4]
  change Matrix.det M4 = Matrix.det MA * Matrix.det MB
  rw [hM, Matrix.det_succ_row_zero, Matrix.det_fin_two, Matrix.det_fin_two]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

private lemma s2xS2OrientChart_transition_det_pos_A6 (a b c d : Bool) {p : SphereS2 × SphereS2}
    (hp1 : p ∈ (s2xS2OrientChart_A6 a b).source) (hp2 : p ∈ (s2xS2OrientChart_A6 c d).source) :
    0 < LinearMap.det (fderiv ℝ (s2xS2OrientChart_A6 c d ∘ (s2xS2OrientChart_A6 a b).symm)
      (s2xS2OrientChart_A6 a b p)).toLinearMap := by
  let z₀ := s2xS2OrientChart_A6 a b p
  let u₀ := (euc4ToEuc2Prod z₀).1
  let v₀ := (euc4ToEuc2Prod z₀).2
  let f₁ : Euc 2 → Euc 2 := fun u => hemiInvA6 c (hemiFwdA6 a u)
  let f₂ : Euc 2 → Euc 2 := fun v => hemiInvA6 d (hemiFwdA6 b v)
  have hu₀_eq : (⟨hemiFwdA6 a u₀, hemiFwdA6_mem_sphere a u₀⟩ : SphereS2) = p.1 :=
    Subtype.ext (hemiFwdA6_hemiInvA6 a hp1.1)
  have hv₀_eq : (⟨hemiFwdA6 b v₀, hemiFwdA6_mem_sphere b v₀⟩ : SphereS2) = p.2 :=
    Subtype.ext (hemiFwdA6_hemiInvA6 b hp1.2)
  have hf1_diff : DifferentiableAt ℝ f₁ u₀ := by
    have hcd := (contDiffAt_hemiInvA6 c (by
      have hp : p.1 ≠ hemiPoleA6 c := hp2.1
      rw [← hu₀_eq] at hp; exact (hemiDenom_pos_A6 c hp).ne')).comp u₀ (contDiff_hemiFwdA6 a).contDiffAt
    exact hcd.differentiableAt (by simp)
  have hf2_diff : DifferentiableAt ℝ f₂ v₀ := by
    have hcd := (contDiffAt_hemiInvA6 d (by
      have hp : p.2 ≠ hemiPoleA6 d := hp2.2
      rw [← hv₀_eq] at hp; exact (hemiDenom_pos_A6 d hp).ne')).comp v₀ (contDiff_hemiFwdA6 b).contDiffAt
    exact hcd.differentiableAt (by simp)
  have hcomp_eq : (s2xS2OrientChart_A6 c d ∘ (s2xS2OrientChart_A6 a b).symm) =
      fun z => euc2ProdCLE_A6 (f₁ (euc2ProdCLE_A6.symm z).1, f₂ (euc2ProdCLE_A6.symm z).2) := rfl
  have hfd : HasFDerivAt (s2xS2OrientChart_A6 c d ∘ (s2xS2OrientChart_A6 a b).symm)
      (euc2ProdCLE_A6.toContinuousLinearMap.comp
        (((fderiv ℝ f₁ u₀).prodMap (fderiv ℝ f₂ v₀)).comp euc2ProdCLE_A6.symm.toContinuousLinearMap)) z₀ := by
    rw [hcomp_eq]
    have hp : HasFDerivAt (fun q : Euc 2 × Euc 2 => (f₁ q.1, f₂ q.2))
        ((fderiv ℝ f₁ u₀).prodMap (fderiv ℝ f₂ v₀)) (euc2ProdCLE_A6.symm z₀) :=
      hf1_diff.hasFDerivAt.prodMap (u₀, v₀) hf2_diff.hasFDerivAt
    exact euc2ProdCLE_A6.hasFDerivAt.comp z₀ (hp.comp z₀ euc2ProdCLE_A6.symm.hasFDerivAt)
  rw [hfd.fderiv, det_euc2Prod_block_A6]
  exact mul_pos (hemi_transition_det_pos_A6 a c (by rw [hu₀_eq]; exact hp2.1))
    (hemi_transition_det_pos_A6 b d (by rw [hv₀_eq]; exact hp2.2))

private def chooseOrientFlag_A6 (s : SphereS2) : Bool := decide (s ≠ southPoleS2_A7)

private lemma mem_hemiChart_choose_A6 (s : SphereS2) :
    s ∈ (hemiChartA6 (chooseOrientFlag_A6 s)).source := by
  by_cases h : s = southPoleS2_A7
  · simp [chooseOrientFlag_A6, h, hemiChartA6, hemiPoleA6, southPoleS2_A7_ne_north]
  · simp [chooseOrientFlag_A6, h, hemiChartA6, hemiPoleA6]

private lemma chartTransition_contDiffOn_A6
    {e₁ e₂ : OpenPartialHomeomorph (SphereS2 × SphereS2) Euc4}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2))
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2)) :
    ContDiffOn ℝ ∞ (e₂ ∘ e₁.symm) (e₁.symm ≫ₕ e₂).source :=
  contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_of_mem_maximalAtlas he₂).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas he₁).mono Set.inter_subset_left)
      (fun _ hz => hz.2))

private lemma chartTransition_fderiv_comp_A6
    {e₁ e₂ e₃ : OpenPartialHomeomorph (SphereS2 × SphereS2) Euc4}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2))
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2))
    (he₃ : e₃ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2))
    {p : SphereS2 × SphereS2} (h1 : p ∈ e₁.source) (h2 : p ∈ e₂.source) (h3 : p ∈ e₃.source) :
    fderiv ℝ (e₃ ∘ e₁.symm) (e₁ p) =
      (fderiv ℝ (e₃ ∘ e₂.symm) (e₂ p)).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)) := by
  have hev : (e₃ ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)] ((e₃ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm)) := by
    have hU : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
      e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
    have hmem : e₁ p ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
      ⟨e₁.map_source h1, by change e₁.symm (e₁ p) ∈ e₂.source; rwa [e₁.left_inv h1]⟩
    filter_upwards [hU.mem_nhds hmem] with z hz
    change e₃ (e₁.symm z) = e₃ (e₂.symm (e₂ (e₁.symm z)))
    rw [e₂.left_inv hz.2]
  have hd1 : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ p) := by
    have hcd := chartTransition_contDiffOn_A6 he₁ he₂
    have hU : IsOpen ((e₁.symm ≫ₕ e₂).source) := (e₁.symm ≫ₕ e₂).open_source
    have hmem : e₁ p ∈ (e₁.symm ≫ₕ e₂).source :=
      ⟨e₁.map_source h1, by change e₁.symm (e₁ p) ∈ e₂.source; rwa [e₁.left_inv h1]⟩
    exact (hcd.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hmem)
  have hd2 : DifferentiableAt ℝ (e₃ ∘ e₂.symm) (e₂ p) := by
    have hcd := chartTransition_contDiffOn_A6 he₂ he₃
    have hU : IsOpen ((e₂.symm ≫ₕ e₃).source) := (e₂.symm ≫ₕ e₃).open_source
    have hmem : e₂ p ∈ (e₂.symm ≫ₕ e₃).source :=
      ⟨e₂.map_source h2, by change e₂.symm (e₂ p) ∈ e₃.source; rwa [e₂.left_inv h2]⟩
    exact (hcd.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hmem)
  have hval : (e₂ ∘ e₁.symm) (e₁ p) = e₂ p := by change e₂ (e₁.symm (e₁ p)) = e₂ p; rw [e₁.left_inv h1]
  rw [hev.fderiv_eq, fderiv_comp (e₁ p) (hval.symm ▸ hd2) hd1, hval]

private lemma chartTransition_det_ne_zero_A6
    {e₁ e₂ : OpenPartialHomeomorph (SphereS2 × SphereS2) Euc4}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2))
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2))
    {p : SphereS2 × SphereS2} (h1 : p ∈ e₁.source) (h2 : p ∈ e₂.source) :
    LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap ≠ 0 := by
  have hcomp := chartTransition_fderiv_comp_A6 he₁ he₂ he₁ h1 h2 h1
  have hid : fderiv ℝ (e₁ ∘ e₁.symm) (e₁ p) = ContinuousLinearMap.id ℝ Euc4 := by
    have hev : (e₁ ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)] id := by
      filter_upwards [e₁.open_target.mem_nhds (e₁.map_source h1)] with z hz
      exact e₁.right_inv hz
    rw [hev.fderiv_eq, fderiv_id]
  rw [hid] at hcomp
  have hdet := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hcomp
  have hid_det : LinearMap.det (ContinuousLinearMap.id ℝ Euc4).toLinearMap = 1 := LinearMap.det_id
  have hcomp_det : LinearMap.det
      ((fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p))).toLinearMap =
      LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)).toLinearMap *
        LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap := LinearMap.det_comp _ _
  rw [hid_det, hcomp_det] at hdet
  intro h0; rw [h0, mul_zero] at hdet; exact one_ne_zero hdet

/-- **Canonical Smooth Orientation on `S² × S²` (`orientS2xS2_A6`)**:
Induced by the 4-chart positively oriented stereographic product atlas `s2xS2OrientChart_A6`. -/
def orientS2xS2_A6 : SmoothOrientation4D (SphereS2 × SphereS2) where
  chartSign e p :=
    let e₀ := s2xS2OrientChart_A6 (chooseOrientFlag_A6 p.1) (chooseOrientFlag_A6 p.2)
    if 0 < LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).toLinearMap then 1 else -1
  chartSign_eq_pm_one e _ p _ := by
    dsimp only; split_ifs <;> [left; right] <;> rfl
  chartSign_compat e₁ he₁ e₂ he₂ p hp1 hp2 := by
    let e₀ := s2xS2OrientChart_A6 (chooseOrientFlag_A6 p.1) (chooseOrientFlag_A6 p.2)
    have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) :=
      s2xS2OrientChart_A6_mem_maximalAtlas _ _
    have hp0 : p ∈ e₀.source := ⟨mem_hemiChart_choose_A6 p.1, mem_hemiChart_choose_A6 p.2⟩
    have hcomp := chartTransition_fderiv_comp_A6 he₀ he₁ he₂ hp0 hp1 hp2
    have hd1 : LinearMap.det (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)).toLinearMap ≠ 0 :=
      chartTransition_det_ne_zero_A6 he₀ he₁ hp0 hp1
    have hd2 : LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap ≠ 0 :=
      chartTransition_det_ne_zero_A6 he₁ he₂ hp1 hp2
    have hdet : LinearMap.det (fderiv ℝ (e₂ ∘ e₀.symm) (e₀ p)).toLinearMap =
        LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)).toLinearMap := by
      rw [hcomp]; exact LinearMap.det_comp _ _
    change (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₀.symm) (e₀ p)).toLinearMap then (1 : ℤ) else -1) =
      (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap then 1 else -1) *
        (if 0 < LinearMap.det (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)).toLinearMap then 1 else -1)
    rw [hdet]
    rcases lt_or_gt_of_ne hd1 with h1 | h1 <;> rcases lt_or_gt_of_ne hd2 with h2 | h2
    · have hp : 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)).toLinearMap := mul_pos_of_neg_of_neg h2 h1
      simp only [hp, not_lt.mpr h2.le, not_lt.mpr h1.le, ↓reduceIte]; norm_num
    · have hn : ¬ 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)).toLinearMap :=
        not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos h2.le h1.le)
      simp only [hn, h2, not_lt.mpr h1.le, ↓reduceIte]; norm_num
    · have hn : ¬ 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)).toLinearMap :=
        not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h2.le h1.le)
      simp only [hn, not_lt.mpr h2.le, h1, ↓reduceIte]; norm_num
    · have hp : 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)).toLinearMap := mul_pos h2 h1
      simp only [hp, h2, h1, ↓reduceIte]; norm_num
  chartSign_locallyConstant e he p hp := by
    let e₀ := s2xS2OrientChart_A6 (chooseOrientFlag_A6 p.1) (chooseOrientFlag_A6 p.2)
    have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) :=
      s2xS2OrientChart_A6_mem_maximalAtlas _ _
    have hp0 : p ∈ e₀.source := ⟨mem_hemiChart_choose_A6 p.1, mem_hemiChart_choose_A6 p.2⟩
    let dFun : SphereS2 × SphereS2 → ℝ := fun q =>
      LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ q)).toLinearMap
    have hdFun_cont : ContinuousAt dFun p := by
      have hcd : ContDiffOn ℝ ∞ (e ∘ e₀.symm) (e₀.symm ≫ₕ e).source :=
        chartTransition_contDiffOn_A6 he₀ he
      have hmem : e₀ p ∈ (e₀.symm ≫ₕ e).source :=
        ⟨e₀.map_source hp0, by change e₀.symm (e₀ p) ∈ e.source; rwa [e₀.left_inv hp0]⟩
      have hfd_cont : ContinuousAt (fderiv ℝ (e ∘ e₀.symm)) (e₀ p) :=
        ((hcd.contDiffAt ((e₀.symm ≫ₕ e).open_source.mem_nhds hmem)).continuousAt_fderiv (by simp))
      have hdet_cont : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
        let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
            fun L => Matrix.det (LinearMap.toMatrix b b L.toLinearMap) :=
          funext fun L => (LinearMap.det_toMatrix b L.toLinearMap).symm
        rw [hEq]
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have hEntry : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.toMatrix b b L.toLinearMap i j) =
            fun L => (L (b j)) i := funext fun L => by simp [LinearMap.toMatrix_apply, b]
        rw [hEntry]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 (b j)).continuous
      exact (hdet_cont.continuousAt.comp hfd_cont).comp (e₀.continuousOn.continuousAt (e₀.open_source.mem_nhds hp0))
    have hdp_ne : dFun p ≠ 0 := chartTransition_det_ne_zero_A6 he₀ he hp0 hp
    have hU_open : IsOpen (e.source ∩ e₀.source) := e.open_source.inter e₀.open_source
    have hsign_ev : ∀ᶠ q in 𝓝 p, (0 < dFun q ↔ 0 < dFun p) := by
      rcases lt_or_gt_of_ne hdp_ne with hlt | hgt
      · filter_upwards [hdFun_cont.eventually (isOpen_Iio.mem_nhds hlt)] with q hq
        exact ⟨fun h => absurd h (not_lt.mpr (mem_Iio.mp hq).le), fun h => absurd h (not_lt.mpr hlt.le)⟩
      · filter_upwards [hdFun_cont.eventually (isOpen_Ioi.mem_nhds hgt)] with q hq
        exact ⟨fun _ => hgt, fun _ => mem_Ioi.mp hq⟩
    filter_upwards [hU_open.mem_nhds ⟨hp, hp0⟩, hsign_ev] with q ⟨hqe, hq0⟩ hsq
    let eq₀ := s2xS2OrientChart_A6 (chooseOrientFlag_A6 q.1) (chooseOrientFlag_A6 q.2)
    have heq₀ : eq₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) :=
      s2xS2OrientChart_A6_mem_maximalAtlas _ _
    have hqq₀ : q ∈ eq₀.source := ⟨mem_hemiChart_choose_A6 q.1, mem_hemiChart_choose_A6 q.2⟩
    have hcomp := chartTransition_fderiv_comp_A6 heq₀ he₀ he hqq₀ hq0 hqe
    have hpos_tr : 0 < LinearMap.det (fderiv ℝ (e₀ ∘ eq₀.symm) (eq₀ q)).toLinearMap :=
      s2xS2OrientChart_transition_det_pos_A6 _ _ _ _ hqq₀ hq0
    have hdet : LinearMap.det (fderiv ℝ (e ∘ eq₀.symm) (eq₀ q)).toLinearMap =
        dFun q * LinearMap.det (fderiv ℝ (e₀ ∘ eq₀.symm) (eq₀ q)).toLinearMap := by
      rw [hcomp]; exact LinearMap.det_comp _ _
    change (if 0 < LinearMap.det (fderiv ℝ (e ∘ eq₀.symm) (eq₀ q)).toLinearMap then (1 : ℤ) else -1) =
      if 0 < dFun p then 1 else -1
    rw [hdet]
    have hiff : 0 < dFun q * LinearMap.det (fderiv ℝ (e₀ ∘ eq₀.symm) (eq₀ q)).toLinearMap ↔ 0 < dFun p := by
      rw [mul_pos_iff_of_pos_right hpos_tr]; exact hsq
    by_cases hp_pos : 0 < dFun p
    · simp only [hp_pos, hiff.mpr hp_pos, ↓reduceIte]
    · simp only [hp_pos, show ¬ 0 < dFun q * LinearMap.det (fderiv ℝ (e₀ ∘ eq₀.symm) (eq₀ q)).toLinearMap from
        fun h => hp_pos (hiff.mp h), ↓reduceIte]

/-! ## Section 2 — Global Euclidean Open Embedding `psiS2xS2_A6 : Euc4 → SphereS2 × SphereS2` -/

private def swap13CLE_A6 : Euc4 ≃L[ℝ] Euc4 :=
  ({ toFun := fun x => WithLp.toLp 2 ![x 0, x 3, x 1, x 2]
     invFun := fun y => WithLp.toLp 2 ![y 0, y 2, y 3, y 1]
     left_inv := fun x => by ext i; fin_cases i <;> rfl
     right_inv := fun y => by ext i; fin_cases i <;> rfl
     map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
     map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } :
    Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv

/-- Global smooth open embedding `Euc4 ↪ SphereS2 × SphereS2` sending
`(x₀, x₁, x₂, x₃) ↦ (σ₊(x₀, x₃), σ₊(x₁, x₂))`. -/
def psiS2xS2_A6 (x : Euc4) : SphereS2 × SphereS2 :=
  (s2xS2OrientChart_A6 true true).symm (swap13CLE_A6 x)

/-- Explicit inverse of `psiS2xS2_A6` on `(S² \ {S}) × (S² \ {S})`. -/
def psiInvS2xS2_A6 (p : SphereS2 × SphereS2) : Euc4 :=
  swap13CLE_A6.symm (s2xS2OrientChart_A6 true true p)

lemma psiS2xS2_A6_apply (x : Euc4) :
    psiS2xS2_A6 x =
      (⟨sphereS2HemispherePlus (WithLp.toLp 2 ![x 0, x 3]), sphereS2HemispherePlus_mem_sphere _⟩,
       ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![x 1, x 2]), sphereS2HemispherePlus_mem_sphere _⟩) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change sphereS2HemispherePlus (WithLp.toLp 2 ![x 0, x 3]) = _; rfl
  · change sphereS2HemispherePlus (WithLp.toLp 2 ![x 1, x 2]) = _; rfl

lemma psiInvS2xS2_A6_psi (x : Euc4) : psiInvS2xS2_A6 (psiS2xS2_A6 x) = x := by
  unfold psiInvS2xS2_A6 psiS2xS2_A6
  rw [(s2xS2OrientChart_A6 true true).right_inv (by trivial), swap13CLE_A6.symm_apply_apply]

lemma psiS2xS2_A6_psiInv {p : SphereS2 × SphereS2}
    (hp1 : p.1 ≠ southPoleS2_A7) (hp2 : p.2 ≠ southPoleS2_A7) :
    psiS2xS2_A6 (psiInvS2xS2_A6 p) = p := by
  unfold psiS2xS2_A6 psiInvS2xS2_A6
  rw [swap13CLE_A6.apply_symm_apply]
  exact (s2xS2OrientChart_A6 true true).left_inv ⟨hp1, hp2⟩

lemma psiS2xS2_A6_mem_range_iff (p : SphereS2 × SphereS2) :
    p ∈ Set.range psiS2xS2_A6 ↔ p.1 ≠ southPoleS2_A7 ∧ p.2 ≠ southPoleS2_A7 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨hemiFwdA6_ne_pole true _, hemiFwdA6_ne_pole true _⟩
  · rintro ⟨h1, h2⟩
    exact ⟨psiInvS2xS2_A6 p, psiS2xS2_A6_psiInv h1 h2⟩

lemma psiS2xS2_A6_injective : Function.Injective psiS2xS2_A6 :=
  Function.LeftInverse.injective psiInvS2xS2_A6_psi

lemma psiS2xS2_A6_contMDiff : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ psiS2xS2_A6 := by
  have he := s2xS2OrientChart_A6_mem_maximalAtlas true true
  have hsym := (contMDiffOn_symm_of_mem_maximalAtlas he).comp
    (swap13CLE_A6.contDiff.contMDiff.contMDiffOn (s := Set.univ))
    (fun _ _ => by trivial)
  exact contMDiffOn_univ.mp hsym

lemma psiS2xS2_A6_isOpenEmbedding : Topology.IsOpenEmbedding psiS2xS2_A6 := by
  have h1 : Topology.IsOpenEmbedding (s2xS2OrientChart_A6 true true).symm := by
    let e := s2xS2OrientChart_A6 true true
    refine ⟨?_, ?_⟩
    · refine ⟨Topology.isInducing_iff_nhds.mpr fun z => ?_, fun a b hab => ?_⟩
      · apply le_antisymm
        · exact (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (by trivial))).tendsto.le_comap
        · intro s hs
          have hmem : e.symm z ∈ e.source := e.map_target (by trivial)
          have hpre := (e.continuousOn.continuousAt (e.open_source.mem_nhds hmem)).preimage_mem_nhds
            (by rwa [e.right_inv (by trivial)])
          refine ⟨e ⁻¹' s ∩ e.source, Filter.inter_mem hpre (e.open_source.mem_nhds hmem), ?_⟩
          intro w hw
          have h1' : e (e.symm w) ∈ s := hw.1
          rwa [e.right_inv (by trivial)] at h1'
      · have := congrArg e hab
        rwa [e.right_inv (by trivial), e.right_inv (by trivial)] at this
    · have hran : Set.range e.symm = e.source := by
        ext p; constructor
        · rintro ⟨z, rfl⟩; exact e.map_target (by trivial)
        · intro hp; exact ⟨e p, e.left_inv hp⟩
      rw [hran]; exact e.open_source
  exact h1.comp swap13CLE_A6.toHomeomorph.isOpenEmbedding

lemma psiS2xS2_A6_bijective_fderiv (x : Euc4) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (psiS2xS2_A6 x) ∘ psiS2xS2_A6) x) := by
  let e := s2xS2OrientChart_A6 true true
  let ec := chartAt Euc4 (psiS2xS2_A6 x)
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) :=
    s2xS2OrientChart_A6_mem_maximalAtlas true true
  have hec : ec ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) :=
    IsManifold.chart_mem_maximalAtlas _
  have hp_e : psiS2xS2_A6 x ∈ e.source := e.map_target (by trivial)
  have hp_ec : psiS2xS2_A6 x ∈ ec.source := mem_chart_source Euc4 _
  have hcomp : ec ∘ psiS2xS2_A6 = (ec ∘ e.symm) ∘ swap13CLE_A6 := rfl
  have hd : DifferentiableAt ℝ (ec ∘ e.symm) (swap13CLE_A6 x) := by
    have hcd : ContDiffOn ℝ ∞ (ec ∘ e.symm) (e.symm ≫ₕ ec).source :=
      chartTransition_contDiffOn_A6 he hec
    have hmem : swap13CLE_A6 x ∈ (e.symm ≫ₕ ec).source := ⟨by trivial, hp_ec⟩
    exact (hcd.differentiableOn (by simp)).differentiableAt ((e.symm ≫ₕ ec).open_source.mem_nhds hmem)
  rw [hcomp, fderiv_comp x hd swap13CLE_A6.differentiableAt, swap13CLE_A6.hasFDerivAt.fderiv]
  have hdet : LinearMap.det (fderiv ℝ (ec ∘ e.symm) (swap13CLE_A6 x)).toLinearMap ≠ 0 := by
    have heq : e (psiS2xS2_A6 x) = swap13CLE_A6 x := e.right_inv (by trivial)
    rw [← heq]
    exact chartTransition_det_ne_zero_A6 he hec hp_e hp_ec
  have hbij_tr : Function.Bijective (fderiv ℝ (ec ∘ e.symm) (swap13CLE_A6 x)) := by
    have hu : IsUnit ((fderiv ℝ (ec ∘ e.symm) (swap13CLE_A6 x)).toLinearMap : Module.End ℝ Euc4) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj : Function.Injective (fderiv ℝ (ec ∘ e.symm) (swap13CLE_A6 x)) := fun a b hab => by
      let invL : Euc4 →ₗ[ℝ] Euc4 := (hu.unit⁻¹ : (Module.End ℝ Euc4)ˣ).val
      have hmul : invL.comp (fderiv ℝ (ec ∘ e.symm) (swap13CLE_A6 x)).toLinearMap = LinearMap.id := hu.unit.inv_mul
      have ha : invL (fderiv ℝ (ec ∘ e.symm) (swap13CLE_A6 x) a) = a := LinearMap.congr_fun hmul a
      have hb : invL (fderiv ℝ (ec ∘ e.symm) (swap13CLE_A6 x) b) = b := LinearMap.congr_fun hmul b
      exact ha.symm.trans ((congrArg invL hab).trans hb)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact hbij_tr.comp swap13CLE_A6.bijective

/-! ## Section 3 — Compactly Supported Finger-Move Diffeomorphism `fingerH_A6` & `fingerHM_A6` -/

private lemma exists_deriv_smoothTransition_bound_A6 :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
  by_cases h0 : t < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h0] with s hs
      exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hs).le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h1 : 1 < t
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with s hs
        exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hs).le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_trans zero_le_one (le_max_right _ _)
    · push Not at h0 h1
      have := hC t ⟨h0, h1⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)

/-- Positive global upper bound on `|deriv Real.smoothTransition t|`. -/
def M_st_A6 : ℝ := exists_deriv_smoothTransition_bound_A6.choose

lemma M_st_A6_pos : 0 < M_st_A6 := exists_deriv_smoothTransition_bound_A6.choose_spec.1

lemma abs_deriv_smoothTransition_le_A6 (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ M_st_A6 := exists_deriv_smoothTransition_bound_A6.choose_spec.2 t

/-- Width parameter `W_H_A6 ≥ 10` ensuring all shear derivatives stay strictly positive. -/
def W_H_A6 : ℝ := max 10 (40 * M_st_A6)

lemma W_H_A6_ge_ten : 10 ≤ W_H_A6 := le_max_left _ _
lemma W_H_A6_ge_40M : 40 * M_st_A6 ≤ W_H_A6 := le_max_right _ _
lemma W_H_A6_pos : 0 < W_H_A6 := lt_of_lt_of_le (by norm_num) W_H_A6_ge_ten

/-- Radial cutoff in `(x₂, x₃)`: `1` on `x₂² + x₃² ≤ 4`, `0` on `x₂² + x₃² ≥ 9`. -/
def fingerRho_A6 (x₂ x₃ : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x₂ ^ 2 + x₃ ^ 2 - 4) / 5)

lemma fingerRho_A6_bounds (x₂ x₃ : ℝ) : 0 ≤ fingerRho_A6 x₂ x₃ ∧ fingerRho_A6 x₂ x₃ ≤ 1 := by
  unfold fingerRho_A6
  constructor <;> linarith [Real.smoothTransition.nonneg ((x₂ ^ 2 + x₃ ^ 2 - 4) / 5),
    Real.smoothTransition.le_one ((x₂ ^ 2 + x₃ ^ 2 - 4) / 5)]

lemma fingerRho_A6_eq_one {x₂ x₃ : ℝ} (h : x₂ ^ 2 + x₃ ^ 2 ≤ 4) : fingerRho_A6 x₂ x₃ = 1 := by
  unfold fingerRho_A6
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma fingerRho_A6_eq_zero {x₂ x₃ : ℝ} (h : 9 ≤ x₂ ^ 2 + x₃ ^ 2) : fingerRho_A6 x₂ x₃ = 0 := by
  unfold fingerRho_A6
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

/-- Smooth plateau `plateau1D a b W x`: `1` on `[a, b]`, `0` outside `[a - W, b + W]`, `|deriv| ≤ M_st / W`. -/
def plateau1D_A6 (a b W x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (a - W)) / W) * (1 - Real.smoothTransition ((x - b) / W))

lemma plateau1D_A6_contDiff (a b W : ℝ) : ContDiff ℝ ∞ (plateau1D_A6 a b W) := by
  unfold plateau1D_A6
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const W)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const W)))

lemma plateau1D_A6_bounds (a b W x : ℝ) : 0 ≤ plateau1D_A6 a b W x ∧ plateau1D_A6 a b W x ≤ 1 := by
  unfold plateau1D_A6
  have h1 := Real.smoothTransition.nonneg ((x - (a - W)) / W)
  have h2 := Real.smoothTransition.le_one ((x - (a - W)) / W)
  have h3 := Real.smoothTransition.nonneg ((x - b) / W)
  have h4 := Real.smoothTransition.le_one ((x - b) / W)
  exact ⟨mul_nonneg h1 (by linarith), by nlinarith⟩

lemma plateau1D_A6_eq_one {a b W x : ℝ} (hW : 0 < W) (ha : a ≤ x) (hb : x ≤ b) :
    plateau1D_A6 a b W x = 1 := by
  unfold plateau1D_A6
  have h1 : 1 ≤ (x - (a - W)) / W := by rw [le_div_iff₀ hW]; linarith
  have h2 : (x - b) / W ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]; ring

lemma plateau1D_A6_eq_zero_of_le {a b W x : ℝ} (hW : 0 < W) (hx : x ≤ a - W) :
    plateau1D_A6 a b W x = 0 := by
  unfold plateau1D_A6
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le), zero_mul]

lemma plateau1D_A6_eq_zero_of_ge {a b W x : ℝ} (hW : 0 < W) (hx : b + W ≤ x) :
    plateau1D_A6 a b W x = 0 := by
  unfold plateau1D_A6
  have h1 : 1 ≤ (x - b) / W := by rw [le_div_iff₀ hW]; linarith
  rw [Real.smoothTransition.one_of_one_le h1]; ring

lemma abs_deriv_plateau1D_A6_le {a b W : ℝ} (hW : 0 < W) (hab : a ≤ b) (x : ℝ) :
    |deriv (plateau1D_A6 a b W) x| ≤ M_st_A6 / W := by
  let f : ℝ → ℝ := fun t => Real.smoothTransition ((t - (a - W)) / W)
  let g : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - b) / W)
  have hfa : HasDerivAt f (deriv Real.smoothTransition ((x - (a - W)) / W) * (1 / W)) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t - (a - W)) / W) (1 / W) x := by
      simpa using ((hasDerivAt_id x).sub_const (a - W)).div_const W
    exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp x h1
  have hga : HasDerivAt g (-(deriv Real.smoothTransition ((x - b) / W) * (1 / W))) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t - b) / W) (1 / W) x := by
      simpa using ((hasDerivAt_id x).sub_const b).div_const W
    have h2 := (hasDerivAt_const x (1 : ℝ)).sub
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp x h1)
    convert h2 using 1
    · funext t; rfl
    · ring
  have hfg : deriv (plateau1D_A6 a b W) x =
      (deriv Real.smoothTransition ((x - (a - W)) / W) * (1 / W)) * g x +
      f x * (-(deriv Real.smoothTransition ((x - b) / W) * (1 / W))) := (hfa.mul hga).deriv
  rw [hfg]
  by_cases hx : x < b
  · -- On `x < b`, `g = 1` near `x`, so `deriv (sT ((·-b)/W)) = 0`!
    have hgb : g x = 1 := by
      dsimp only [g]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hW.le)]; ring
    have hdg0 : deriv Real.smoothTransition ((x - b) / W) = 0 := by
      have hneg : (x - b) / W < 0 := div_neg_of_neg_of_pos (by linarith) hW
      have hev : Real.smoothTransition =ᶠ[𝓝 ((x - b) / W)] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hneg] with s hs
        exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hs).le
      rw [hev.deriv_eq, deriv_const]
    rw [hgb, hdg0, zero_mul, neg_zero, mul_zero, add_zero, mul_one, abs_mul, one_div,
      abs_inv, abs_of_pos hW, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (abs_deriv_smoothTransition_le_A6 _) hW.le
  · push Not at hx
    have hfa1 : f x = 1 := by
      dsimp only [f]
      exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hW]; linarith)
    have hdf0 : deriv Real.smoothTransition ((x - (a - W)) / W) = 0 := by
      by_cases hgt : 1 < (x - (a - W)) / W
      · have hev : Real.smoothTransition =ᶠ[𝓝 ((x - (a - W)) / W)] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hs).le
        rw [hev.deriv_eq, deriv_const]
      · -- At the single point `x = a = b`, `(x - b) / W = 0` and `(x - (a - W)) / W = 1`, both `deriv = 0`!
        have heq1 : (x - (a - W)) / W = 1 := by
          have hge : 1 ≤ (x - (a - W)) / W := by rw [le_div_iff₀ hW]; linarith
          linarith
        rw [heq1]
        have hloc : IsLocalMax Real.smoothTransition 1 := by
          filter_upwards with s; rw [Real.smoothTransition.one_of_one_le le_rfl]
          exact Real.smoothTransition.le_one s
        exact hloc.deriv_eq_zero
    rw [hfa1, hdf0, zero_mul, zero_mul, zero_add, one_mul, abs_neg, abs_mul, one_div,
      abs_inv, abs_of_pos hW, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (abs_deriv_smoothTransition_le_A6 _) hW.le

/-- Horizontal finger-move profile `φ(y)`:
- `0` for `y ≥ -3/2` and `y ≤ -(10 + 2 W_H_A6)`
- `-3 - 2 y` on `y ∈ [-9/2, -5/2]` (sending `x₀ = 4 ↦ 2(y + 7/2) ∈ [-2, 2]`)
- `∈ [0, 8]` everywhere! -/
def fingerPhi_A6 (y : ℝ) : ℝ :=
  Real.smoothTransition ((y + (10 + 2 * W_H_A6)) / W_H_A6) *
    (Real.smoothTransition (y + 11 / 2) * (1 - Real.smoothTransition (y + 5 / 2)) * (-3 - 2 * y) +
      (1 - Real.smoothTransition (y + 11 / 2)) * 6)

lemma fingerPhi_A6_contDiff : ContDiff ℝ ∞ fingerPhi_A6 := by
  unfold fingerPhi_A6
  have h1 : ContDiff ℝ ∞ (fun y : ℝ => Real.smoothTransition ((y + (10 + 2 * W_H_A6)) / W_H_A6)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.add contDiff_const).div_const W_H_A6)
  have h2 : ContDiff ℝ ∞ (fun y : ℝ => Real.smoothTransition (y + 11 / 2)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.add contDiff_const)
  have h3 : ContDiff ℝ ∞ (fun y : ℝ => Real.smoothTransition (y + 5 / 2)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.add contDiff_const)
  exact h1.mul (((h2.mul (contDiff_const.sub h3)).mul (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
    ((contDiff_const.sub h2).mul contDiff_const))

lemma fingerPhi_A6_bounds (y : ℝ) : 0 ≤ fingerPhi_A6 y ∧ fingerPhi_A6 y ≤ 8 := by
  unfold fingerPhi_A6
  have hu0 := Real.smoothTransition.nonneg ((y + (10 + 2 * W_H_A6)) / W_H_A6)
  have hu1 := Real.smoothTransition.le_one ((y + (10 + 2 * W_H_A6)) / W_H_A6)
  have hL0 := Real.smoothTransition.nonneg (y + 11 / 2)
  have hL1 := Real.smoothTransition.le_one (y + 11 / 2)
  have hR0 := Real.smoothTransition.nonneg (y + 5 / 2)
  have hR1 := Real.smoothTransition.le_one (y + 5 / 2)
  set inner := Real.smoothTransition (y + 11 / 2) * (1 - Real.smoothTransition (y + 5 / 2)) * (-3 - 2 * y) +
    (1 - Real.smoothTransition (y + 11 / 2)) * 6
  have hinner : 0 ≤ inner ∧ inner ≤ 8 := by
    by_cases hhi : -3 / 2 ≤ y
    · have hR : Real.smoothTransition (y + 5 / 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hL : Real.smoothTransition (y + 11 / 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      dsimp only [inner]; rw [hR, hL]; norm_num
    · by_cases hlo : y ≤ -11 / 2
      · have hL : Real.smoothTransition (y + 11 / 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        dsimp only [inner]; rw [hL]; norm_num
      · push Not at hhi hlo
        have hv0 : 0 ≤ -3 - 2 * y := by linarith
        have hv8 : -3 - 2 * y ≤ 8 := by linarith
        dsimp only [inner]
        constructor
        · have : 0 ≤ Real.smoothTransition (y + 11 / 2) * (1 - Real.smoothTransition (y + 5 / 2)) * (-3 - 2 * y) :=
            mul_nonneg (mul_nonneg hL0 (by linarith)) hv0
          nlinarith
        · have hterm1 : Real.smoothTransition (y + 11 / 2) * (1 - Real.smoothTransition (y + 5 / 2)) * (-3 - 2 * y) ≤
              Real.smoothTransition (y + 11 / 2) * 8 := by
            have ha : (1 - Real.smoothTransition (y + 5 / 2)) * (-3 - 2 * y) ≤ 8 := by nlinarith
            have := mul_le_mul_of_nonneg_left ha hL0
            linarith
          linarith
  exact ⟨mul_nonneg hu0 hinner.1, by nlinarith⟩

lemma fingerPhi_A6_eq_zero_of_ge {y : ℝ} (hy : -3 / 2 ≤ y) : fingerPhi_A6 y = 0 := by
  unfold fingerPhi_A6
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ y + 5 / 2 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ y + 11 / 2 by linarith)]
  ring

lemma fingerPhi_A6_eq_zero_of_le {y : ℝ} (hy : y ≤ -(10 + 2 * W_H_A6)) : fingerPhi_A6 y = 0 := by
  unfold fingerPhi_A6
  have hle : (y + (10 + 2 * W_H_A6)) / W_H_A6 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) W_H_A6_pos.le
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]

lemma fingerPhi_A6_mid {y : ℝ} (hlo : -9 / 2 ≤ y) (hhi : y ≤ -5 / 2) :
    fingerPhi_A6 y = -3 - 2 * y := by
  unfold fingerPhi_A6
  have hW := W_H_A6_ge_ten
  have h1 : 1 ≤ (y + (10 + 2 * W_H_A6)) / W_H_A6 := by rw [le_div_iff₀ W_H_A6_pos]; linarith
  rw [Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le (show 1 ≤ y + 11 / 2 by linarith),
    Real.smoothTransition.zero_of_nonpos (show y + 5 / 2 ≤ 0 by linarith)]
  ring

lemma fingerPhi_A6_le_two_of_ge {y : ℝ} (hlo : -5 / 2 ≤ y) : fingerPhi_A6 y ≤ 2 := by
  by_cases hhi : -3 / 2 ≤ y
  · rw [fingerPhi_A6_eq_zero_of_ge hhi]; norm_num
  · push Not at hhi
    unfold fingerPhi_A6
    have hL : Real.smoothTransition (y + 11 / 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hR0 := Real.smoothTransition.nonneg (y + 5 / 2)
    have hR1 := Real.smoothTransition.le_one (y + 5 / 2)
    have hu0 := Real.smoothTransition.nonneg ((y + (10 + 2 * W_H_A6)) / W_H_A6)
    have hu1 := Real.smoothTransition.le_one ((y + (10 + 2 * W_H_A6)) / W_H_A6)
    rw [hL]
    have hlin0 : 0 ≤ -3 - 2 * y := by linarith
    have hlin2 : -3 - 2 * y ≤ 2 := by linarith
    have hinner0 : 0 ≤ (1 - Real.smoothTransition (y + 5 / 2)) * (-3 - 2 * y) := by nlinarith
    have hinner2 : (1 - Real.smoothTransition (y + 5 / 2)) * (-3 - 2 * y) ≤ 2 := by nlinarith
    nlinarith

lemma fingerPhi_A6_ge_six_of_mid {y : ℝ} (hlo : -(10 + W_H_A6) ≤ y) (hhi : y ≤ -9 / 2) :
    6 ≤ fingerPhi_A6 y := by
  unfold fingerPhi_A6
  have h1 : 1 ≤ (y + (10 + 2 * W_H_A6)) / W_H_A6 := by rw [le_div_iff₀ W_H_A6_pos]; linarith
  have hR : Real.smoothTransition (y + 5 / 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [Real.smoothTransition.one_of_one_le h1, hR]
  have hL0 := Real.smoothTransition.nonneg (y + 11 / 2)
  have hL1 := Real.smoothTransition.le_one (y + 11 / 2)
  nlinarith

/-- Vertical arch-shaping profile `g(x₀)`:
- `11/2 - x₀/2 - 2 x₀²` on `|x₀| ≤ 2`
- `≤ 0` on `|x₀| ≥ 2`
- `0` on `x₀² ≥ 6` (in particular `|x₀| ≥ 3`)
- `|g(x₀)| ≤ 20` everywhere! -/
def fingerG_A6 (x₀ : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((x₀ ^ 2 - 4) / 2)) * (11 / 2 - x₀ / 2 - 2 * x₀ ^ 2)

lemma fingerG_A6_contDiff : ContDiff ℝ ∞ fingerG_A6 := by
  unfold fingerG_A6
  exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const 2))).mul
    ((contDiff_const.sub (contDiff_id.div_const 2)).sub (contDiff_const.mul (contDiff_id.pow 2)))

lemma fingerG_A6_mid {x₀ : ℝ} (hx : |x₀| ≤ 2) :
    fingerG_A6 x₀ = 11 / 2 - x₀ / 2 - 2 * x₀ ^ 2 := by
  unfold fingerG_A6
  have hsq : x₀ ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x₀]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma fingerG_A6_eq_zero_of_sq_ge {x₀ : ℝ} (hx : 6 ≤ x₀ ^ 2) : fingerG_A6 x₀ = 0 := by
  unfold fingerG_A6
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma fingerG_A6_nonpos_of_abs_ge {x₀ : ℝ} (hx : 2 ≤ |x₀|) : fingerG_A6 x₀ ≤ 0 := by
  unfold fingerG_A6
  have h1 : 0 ≤ 1 - Real.smoothTransition ((x₀ ^ 2 - 4) / 2) := by
    linarith [Real.smoothTransition.le_one ((x₀ ^ 2 - 4) / 2)]
  have hsq : 4 ≤ x₀ ^ 2 := by rw [← sq_abs]; nlinarith
  have hneg : 11 / 2 - x₀ / 2 - 2 * x₀ ^ 2 ≤ 0 := by
    have habs : x₀ ≤ |x₀| := le_abs_self x₀
    have hnab : -x₀ ≤ |x₀| := neg_le_abs x₀
    nlinarith [sq_abs x₀]
  exact mul_nonpos_of_nonneg_of_nonpos h1 hneg

lemma abs_fingerG_A6_le (x₀ : ℝ) : |fingerG_A6 x₀| ≤ 20 := by
  by_cases h6 : 6 ≤ x₀ ^ 2
  · rw [fingerG_A6_eq_zero_of_sq_ge h6, abs_zero]; norm_num
  · push Not at h6
    unfold fingerG_A6
    have hc0 : 0 ≤ 1 - Real.smoothTransition ((x₀ ^ 2 - 4) / 2) := by
      linarith [Real.smoothTransition.le_one ((x₀ ^ 2 - 4) / 2)]
    have hc1 : 1 - Real.smoothTransition ((x₀ ^ 2 - 4) / 2) ≤ 1 := by
      linarith [Real.smoothTransition.nonneg ((x₀ ^ 2 - 4) / 2)]
    rw [abs_mul, abs_of_nonneg hc0]
    have hx3 : |x₀| ≤ 3 := by
      rw [abs_le]; constructor <;> nlinarith
    have hq : |11 / 2 - x₀ / 2 - 2 * x₀ ^ 2| ≤ 20 := by
      rw [abs_le]; have := abs_le.mp hx3; constructor <;> nlinarith [sq_nonneg x₀]
    nlinarith [abs_nonneg (11 / 2 - x₀ / 2 - 2 * x₀ ^ 2)]

/-- Shear A: `(x₀, x₁, x₂, x₃) ↦ (x₀ - ρ(x₂, x₃) α(x₀) φ(x₁), x₁, x₂, x₃)`. -/
def fingerHA_A6 (x : Euc4) : Euc4 :=
  WithLp.toLp 2 ![
    x 0 - fingerRho_A6 (x 2) (x 3) * plateau1D_A6 (-10) 10 W_H_A6 (x 0) * fingerPhi_A6 (x 1),
    x 1, x 2, x 3]

/-- Shear B: `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁ + ρ(x₂, x₃) μ(x₁) g(x₀), x₂, x₃)`. -/
def fingerHB_A6 (x : Euc4) : Euc4 :=
  WithLp.toLp 2 ![
    x 0,
    x 1 + fingerRho_A6 (x 2) (x 3) * plateau1D_A6 (-6) 6 W_H_A6 (x 1) * fingerG_A6 (x 0),
    x 2, x 3]

/-- Compactly supported finger-move diffeomorphism `fingerH_A6 = fingerHB_A6 ∘ fingerHA_A6`. -/
def fingerH_A6 (x : Euc4) : Euc4 := fingerHB_A6 (fingerHA_A6 x)

/-- Compact support box `K_H_A6 ⊂ Euc4` of `fingerH_A6`. -/
def fingerBox_A6 : Set Euc4 :=
  {x : Euc4 | |x 0| ≤ 10 + W_H_A6 ∧ -(10 + 2 * W_H_A6) ≤ x 1 ∧ x 1 ≤ 6 + W_H_A6 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 9}

lemma isCompact_fingerBox_A6 : IsCompact fingerBox_A6 := by
  have hcl : IsClosed fingerBox_A6 := by
    refine ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs) continuous_const).inter
      ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous continuous_const).inter
          (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.pow 2).add
            ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.pow 2)) continuous_const))))
  have hbd : Bornology.IsBounded fingerBox_A6 := by
    let R : ℝ := 20 + 3 * W_H_A6
    refine Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 4 * R) |>.subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    have hW := W_H_A6_pos
    have hsq : ‖x‖ ^ 2 ≤ (4 * R) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 : x 0 ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; nlinarith [hx.1, abs_nonneg (x 0)]
      have h1 : x 1 ^ 2 ≤ R ^ 2 := by
        have habs : |x 1| ≤ R := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2.1]⟩
        rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
      have h23 : x 2 ^ 2 + x 3 ^ 2 ≤ R ^ 2 := by nlinarith [hx.2.2.2]
      nlinarith
    nlinarith [norm_nonneg x]
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

private lemma fingerHA_A6_deriv0_pos (x₁ x₂ x₃ : ℝ) (t : ℝ) :
    0 < deriv (fun s : ℝ => s - fingerRho_A6 x₂ x₃ * plateau1D_A6 (-10) 10 W_H_A6 s * fingerPhi_A6 x₁) t := by
  have h1 : HasDerivAt (fun s : ℝ => s - fingerRho_A6 x₂ x₃ * plateau1D_A6 (-10) 10 W_H_A6 s * fingerPhi_A6 x₁)
      (1 - fingerRho_A6 x₂ x₃ * deriv (plateau1D_A6 (-10) 10 W_H_A6) t * fingerPhi_A6 x₁) t := by
    have hd := ((plateau1D_A6_contDiff (-10) 10 W_H_A6).differentiable (by simp) t).hasDerivAt
    have hsub := HasDerivAt.sub (hasDerivAt_id t) ((hd.const_mul (fingerRho_A6 x₂ x₃)).mul_const (fingerPhi_A6 x₁))
    convert hsub using 1; rfl
  rw [h1.deriv]
  have hρ := fingerRho_A6_bounds x₂ x₃
  have hφ := fingerPhi_A6_bounds x₁
  have hdp := abs_deriv_plateau1D_A6_le (a := -10) (b := 10) W_H_A6_pos (by norm_num) t
  have hbound : |fingerRho_A6 x₂ x₃ * deriv (plateau1D_A6 (-10) 10 W_H_A6) t * fingerPhi_A6 x₁| ≤ 1 / 5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ.1, abs_of_nonneg hφ.1]
    have hM : M_st_A6 / W_H_A6 ≤ 1 / 40 := by
      rw [div_le_div_iff₀ W_H_A6_pos (by norm_num)]; linarith [W_H_A6_ge_40M]
    have h1' : fingerRho_A6 x₂ x₃ * |deriv (plateau1D_A6 (-10) 10 W_H_A6) t| ≤ 1 / 40 := by
      nlinarith [abs_nonneg (deriv (plateau1D_A6 (-10) 10 W_H_A6) t)]
    nlinarith
  linarith [(abs_le.mp hbound).2]

private lemma fingerHB_A6_deriv1_pos (x₀ x₂ x₃ : ℝ) (t : ℝ) :
    0 < deriv (fun s : ℝ => s + fingerRho_A6 x₂ x₃ * plateau1D_A6 (-6) 6 W_H_A6 s * fingerG_A6 x₀) t := by
  have h1 : HasDerivAt (fun s : ℝ => s + fingerRho_A6 x₂ x₃ * plateau1D_A6 (-6) 6 W_H_A6 s * fingerG_A6 x₀)
      (1 + fingerRho_A6 x₂ x₃ * deriv (plateau1D_A6 (-6) 6 W_H_A6) t * fingerG_A6 x₀) t := by
    have hd := ((plateau1D_A6_contDiff (-6) 6 W_H_A6).differentiable (by simp) t).hasDerivAt
    have hadd := HasDerivAt.add (hasDerivAt_id t) ((hd.const_mul (fingerRho_A6 x₂ x₃)).mul_const (fingerG_A6 x₀))
    convert hadd using 1; rfl
  rw [h1.deriv]
  have hρ := fingerRho_A6_bounds x₂ x₃
  have hg := abs_fingerG_A6_le x₀
  have hdp := abs_deriv_plateau1D_A6_le (a := -6) (b := 6) W_H_A6_pos (by norm_num) t
  have hbound : |fingerRho_A6 x₂ x₃ * deriv (plateau1D_A6 (-6) 6 W_H_A6) t * fingerG_A6 x₀| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ.1]
    have hM : M_st_A6 / W_H_A6 ≤ 1 / 40 := by
      rw [div_le_div_iff₀ W_H_A6_pos (by norm_num)]; linarith [W_H_A6_ge_40M]
    have h1' : fingerRho_A6 x₂ x₃ * |deriv (plateau1D_A6 (-6) 6 W_H_A6) t| ≤ 1 / 40 := by
      nlinarith [abs_nonneg (deriv (plateau1D_A6 (-6) 6 W_H_A6) t)]
    nlinarith [abs_nonneg (fingerG_A6 x₀)]
  linarith [(abs_le.mp hbound).1]

lemma fingerHA_A6_contDiff : ContDiff ℝ ∞ fingerHA_A6 := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ (fun x : Euc4 => x j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hρ : ContDiff ℝ ∞ (fun x : Euc4 => fingerRho_A6 (x 2) (x 3)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((((hc 2).pow 2).add ((hc 3).pow 2)).sub contDiff_const).div_const 5))
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (hc 0).sub ((hρ.mul ((plateau1D_A6_contDiff (-10) 10 W_H_A6).comp (hc 0))).mul
      (fingerPhi_A6_contDiff.comp (hc 1)))
  · exact hc 1
  · exact hc 2
  · exact hc 3

lemma fingerHB_A6_contDiff : ContDiff ℝ ∞ fingerHB_A6 := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ (fun x : Euc4 => x j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hρ : ContDiff ℝ ∞ (fun x : Euc4 => fingerRho_A6 (x 2) (x 3)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((((hc 2).pow 2).add ((hc 3).pow 2)).sub contDiff_const).div_const 5))
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact hc 0
  · exact (hc 1).add ((hρ.mul ((plateau1D_A6_contDiff (-6) 6 W_H_A6).comp (hc 1))).mul
      (fingerG_A6_contDiff.comp (hc 0)))
  · exact hc 2
  · exact hc 3

lemma fingerH_A6_contDiff : ContDiff ℝ ∞ fingerH_A6 :=
  fingerHB_A6_contDiff.comp fingerHA_A6_contDiff

lemma fingerHA_A6_injective : Function.Injective fingerHA_A6 := by
  intro x y h
  have h0 := congrArg (fun z : Euc4 => z 0) h
  have h1 : x 1 = y 1 := by simpa [fingerHA_A6] using congrArg (fun z : Euc4 => z 1) h
  have h2 : x 2 = y 2 := by simpa [fingerHA_A6] using congrArg (fun z : Euc4 => z 2) h
  have h3 : x 3 = y 3 := by simpa [fingerHA_A6] using congrArg (fun z : Euc4 => z 3) h
  simp only [fingerHA_A6, WithLp.ofLp_toLp, Matrix.cons_val_zero, h1, h2, h3] at h0
  have hsm : StrictMono (fun s : ℝ => s - fingerRho_A6 (y 2) (y 3) * plateau1D_A6 (-10) 10 W_H_A6 s * fingerPhi_A6 (y 1)) :=
    strictMono_of_deriv_pos (fingerHA_A6_deriv0_pos (y 1) (y 2) (y 3))
  have hx0 : x 0 = y 0 := hsm.injective h0
  ext i; fin_cases i <;> assumption

lemma fingerHB_A6_injective : Function.Injective fingerHB_A6 := by
  intro x y h
  have h0 : x 0 = y 0 := by simpa [fingerHB_A6] using congrArg (fun z : Euc4 => z 0) h
  have h1 := congrArg (fun z : Euc4 => z 1) h
  have h2 : x 2 = y 2 := by simpa [fingerHB_A6] using congrArg (fun z : Euc4 => z 2) h
  have h3 : x 3 = y 3 := by simpa [fingerHB_A6] using congrArg (fun z : Euc4 => z 3) h
  simp only [fingerHB_A6, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, h0, h2, h3] at h1
  have hsm : StrictMono (fun s : ℝ => s + fingerRho_A6 (y 2) (y 3) * plateau1D_A6 (-6) 6 W_H_A6 s * fingerG_A6 (y 0)) :=
    strictMono_of_deriv_pos (fingerHB_A6_deriv1_pos (y 0) (y 2) (y 3))
  have hx1 : x 1 = y 1 := hsm.injective h1
  ext i; fin_cases i <;> assumption

lemma fingerH_A6_injective : Function.Injective fingerH_A6 :=
  fingerHB_A6_injective.comp fingerHA_A6_injective

lemma fingerHA_A6_bijective_fderiv (x : Euc4) : Function.Bijective (fderiv ℝ fingerHA_A6 x) := by
  have hinj : Function.Injective (fderiv ℝ fingerHA_A6 x) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hdiff := fingerHA_A6_contDiff.differentiable (by simp) x
    have hcoord (i : Fin 4) : fderiv ℝ (fun z : Euc4 => fingerHA_A6 z i) x v = 0 := by
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fingerHA_A6) x v = 0
      rw [hc]; simp [hv]
    have hv1 : v 1 = 0 := by
      have h := hcoord 1
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) x v = 0 at h
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).fderiv] at h; exact h
    have hv2 : v 2 = 0 := by
      have h := hcoord 2
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))) x v = 0 at h
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).fderiv] at h; exact h
    have hv3 : v 3 = 0 := by
      have h := hcoord 3
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))) x v = 0 at h
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).fderiv] at h; exact h
    let g0 : ℝ → Euc4 := fun t => WithLp.toLp 2 ![t, x 1, x 2, x 3]
    have hg0_d : HasDerivAt g0 (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) (x 0) := by
      have hpi : HasDerivAt (fun t : ℝ => ![t, x 1, x 2, x 3]) ![1, 0, 0, 0] (x 0) :=
        hasDerivAt_pi.mpr fun i => by
          fin_cases i
          · exact hasDerivAt_id (x 0)
          · exact hasDerivAt_const (x 0) (x 1)
          · exact hasDerivAt_const (x 0) (x 2)
          · exact hasDerivAt_const (x 0) (x 3)
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt (x 0) hpi
    have hg0_val : g0 (x 0) = x := by ext i; fin_cases i <;> rfl
    have hv_eq : v = v 0 • (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4) := by
      ext i; fin_cases i <;> simp [hv1, hv2, hv3]
    have hdiff' : HasFDerivAt fingerHA_A6 (fderiv ℝ fingerHA_A6 x) (g0 (x 0)) :=
      hg0_val.symm ▸ hdiff.hasFDerivAt
    have hcomp := hdiff'.comp_hasDerivAt (x 0) hg0_d
    have hcomp0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt (x 0) hcomp).deriv
    have hpos := fingerHA_A6_deriv0_pos (x 1) (x 2) (x 3) (x 0)
    have hzero : fderiv ℝ fingerHA_A6 x (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) 0 * v 0 = 0 := by
      have := congrArg (fun z : Euc4 => z 0) hv
      rw [hv_eq, map_smul, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
      linarith
    have hderiv_eq : deriv (fun t : ℝ => fingerHA_A6 (g0 t) 0) (x 0) =
        fderiv ℝ fingerHA_A6 x (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) 0 := hcomp0
    have hne : fderiv ℝ fingerHA_A6 x (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) 0 ≠ 0 := by
      rw [← hderiv_eq]; exact hpos.ne'
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hzero).resolve_left hne
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma fingerHB_A6_bijective_fderiv (x : Euc4) : Function.Bijective (fderiv ℝ fingerHB_A6 x) := by
  have hinj : Function.Injective (fderiv ℝ fingerHB_A6 x) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hdiff := fingerHB_A6_contDiff.differentiable (by simp) x
    have hcoord (i : Fin 4) : fderiv ℝ (fun z : Euc4 => fingerHB_A6 z i) x v = 0 := by
      have hc := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fingerHB_A6) x v = 0
      rw [hc]; simp [hv]
    have hv0 : v 0 = 0 := by
      have h := hcoord 0
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) x v = 0 at h
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).fderiv] at h; exact h
    have hv2 : v 2 = 0 := by
      have h := hcoord 2
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))) x v = 0 at h
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).fderiv] at h; exact h
    have hv3 : v 3 = 0 := by
      have h := hcoord 3
      change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))) x v = 0 at h
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).fderiv] at h; exact h
    let g1 : ℝ → Euc4 := fun t => WithLp.toLp 2 ![x 0, t, x 2, x 3]
    have hg1_d : HasDerivAt g1 (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) (x 1) := by
      have hpi : HasDerivAt (fun t : ℝ => ![x 0, t, x 2, x 3]) ![0, 1, 0, 0] (x 1) :=
        hasDerivAt_pi.mpr fun i => by
          fin_cases i
          · exact hasDerivAt_const (x 1) (x 0)
          · exact hasDerivAt_id (x 1)
          · exact hasDerivAt_const (x 1) (x 2)
          · exact hasDerivAt_const (x 1) (x 3)
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt (x 1) hpi
    have hg1_val : g1 (x 1) = x := by ext i; fin_cases i <;> rfl
    have hv_eq : v = v 1 • (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] : Euc4) := by
      ext i; fin_cases i <;> simp [hv0, hv2, hv3]
    have hdiff' : HasFDerivAt fingerHB_A6 (fderiv ℝ fingerHB_A6 x) (g1 (x 1)) :=
      hg1_val.symm ▸ hdiff.hasFDerivAt
    have hcomp := hdiff'.comp_hasDerivAt (x 1) hg1_d
    have hcomp1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp_hasDerivAt (x 1) hcomp).deriv
    have hpos := fingerHB_A6_deriv1_pos (x 0) (x 2) (x 3) (x 1)
    have hzero : fderiv ℝ fingerHB_A6 x (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) 1 * v 1 = 0 := by
      have := congrArg (fun z : Euc4 => z 1) hv
      rw [hv_eq, map_smul, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
      linarith
    have hderiv_eq : deriv (fun t : ℝ => fingerHB_A6 (g1 t) 1) (x 1) =
        fderiv ℝ fingerHB_A6 x (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) 1 := hcomp1
    have hne : fderiv ℝ fingerHB_A6 x (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) 1 ≠ 0 := by
      rw [← hderiv_eq]; exact hpos.ne'
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hzero).resolve_left hne
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma fingerH_A6_bijective_fderiv (x : Euc4) : Function.Bijective (fderiv ℝ fingerH_A6 x) := by
  have hcomp : fderiv ℝ fingerH_A6 x =
      (fderiv ℝ fingerHB_A6 (fingerHA_A6 x)).comp (fderiv ℝ fingerHA_A6 x) :=
    fderiv_comp x (fingerHB_A6_contDiff.differentiable (by simp) _)
      (fingerHA_A6_contDiff.differentiable (by simp) x)
  rw [hcomp]
  exact (fingerHB_A6_bijective_fderiv _).comp (fingerHA_A6_bijective_fderiv x)

lemma fingerHA_A6_eq_self_of_not_mem {x : Euc4} (hx : x ∉ fingerBox_A6) : fingerHA_A6 x = x := by
  unfold fingerBox_A6 at hx; simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hx
  have hzero : fingerRho_A6 (x 2) (x 3) * plateau1D_A6 (-10) 10 W_H_A6 (x 0) * fingerPhi_A6 (x 1) = 0 := by
    rcases hx with h0 | h1lo | h1hi | h23
    · have hα : plateau1D_A6 (-10) 10 W_H_A6 (x 0) = 0 := by
        rcases lt_abs.mp h0 with hpos | hneg
        · exact plateau1D_A6_eq_zero_of_ge W_H_A6_pos hpos.le
        · exact plateau1D_A6_eq_zero_of_le W_H_A6_pos (by linarith)
      rw [hα, mul_zero, zero_mul]
    · rw [fingerPhi_A6_eq_zero_of_le h1lo.le, mul_zero]
    · rw [fingerPhi_A6_eq_zero_of_ge (by linarith [W_H_A6_pos]), mul_zero]
    · rw [fingerRho_A6_eq_zero h23.le, zero_mul, zero_mul]
  ext i; fin_cases i
  · change x 0 - _ = x 0; rw [hzero, sub_zero]
  · rfl
  · rfl
  · rfl

lemma fingerHB_A6_eq_self_of_not_mem {x : Euc4} (hx : x ∉ fingerBox_A6) : fingerHB_A6 x = x := by
  unfold fingerBox_A6 at hx; simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hx
  have hzero : fingerRho_A6 (x 2) (x 3) * plateau1D_A6 (-6) 6 W_H_A6 (x 1) * fingerG_A6 (x 0) = 0 := by
    rcases hx with h0 | h1lo | h1hi | h23
    · have h6 : 6 ≤ x 0 ^ 2 := by
        have h10 : 10 ≤ |x 0| := by linarith [W_H_A6_pos]
        rw [← sq_abs]; nlinarith
      rw [fingerG_A6_eq_zero_of_sq_ge h6, mul_zero]
    · rw [plateau1D_A6_eq_zero_of_le W_H_A6_pos (by linarith [W_H_A6_pos]), mul_zero, zero_mul]
    · rw [plateau1D_A6_eq_zero_of_ge W_H_A6_pos h1hi.le, mul_zero, zero_mul]
    · rw [fingerRho_A6_eq_zero h23.le, zero_mul, zero_mul]
  ext i; fin_cases i
  · rfl
  · change x 1 + _ = x 1; rw [hzero, add_zero]
  · rfl
  · rfl

lemma fingerH_A6_eq_self_of_not_mem {x : Euc4} (hx : x ∉ fingerBox_A6) : fingerH_A6 x = x := by
  unfold fingerH_A6
  rw [fingerHA_A6_eq_self_of_not_mem hx, fingerHB_A6_eq_self_of_not_mem hx]

lemma fingerH_A6_maps_box {x : Euc4} (hx : x ∈ fingerBox_A6) : fingerH_A6 x ∈ fingerBox_A6 := by
  -- First `fingerHA_A6 x ∈ fingerBox_A6`: since `s ↦ s - ρ α(s) φ` is strictly monotone fixing `±(10+W)`!
  have hA : fingerHA_A6 x ∈ fingerBox_A6 := by
    let f : ℝ → ℝ := fun s => s - fingerRho_A6 (x 2) (x 3) * plateau1D_A6 (-10) 10 W_H_A6 s * fingerPhi_A6 (x 1)
    have hsm : StrictMono f := strictMono_of_deriv_pos (fingerHA_A6_deriv0_pos (x 1) (x 2) (x 3))
    have hlo : f (-(10 + W_H_A6)) = -(10 + W_H_A6) := by
      dsimp only [f]; rw [plateau1D_A6_eq_zero_of_le W_H_A6_pos (by linarith), mul_zero, zero_mul, sub_zero]
    have hhi : f (10 + W_H_A6) = 10 + W_H_A6 := by
      dsimp only [f]; rw [plateau1D_A6_eq_zero_of_ge W_H_A6_pos le_rfl, mul_zero, zero_mul, sub_zero]
    have h0 := abs_le.mp hx.1
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, hx.2.1, hx.2.2.1, hx.2.2.2⟩
    · calc -(10 + W_H_A6) = f (-(10 + W_H_A6)) := hlo.symm
        _ ≤ f (x 0) := hsm.monotone h0.1
    · calc f (x 0) ≤ f (10 + W_H_A6) := hsm.monotone h0.2
        _ = 10 + W_H_A6 := hhi
  -- Next `fingerHB_A6 (fingerHA_A6 x) ∈ fingerBox_A6`!
  let y := fingerHA_A6 x
  let g : ℝ → ℝ := fun s => s + fingerRho_A6 (y 2) (y 3) * plateau1D_A6 (-6) 6 W_H_A6 s * fingerG_A6 (y 0)
  have hsm : StrictMono g := strictMono_of_deriv_pos (fingerHB_A6_deriv1_pos (y 0) (y 2) (y 3))
  have hlo : g (-(10 + 2 * W_H_A6)) = -(10 + 2 * W_H_A6) := by
    dsimp only [g]; rw [plateau1D_A6_eq_zero_of_le W_H_A6_pos (by linarith [W_H_A6_pos]), mul_zero, zero_mul, add_zero]
  have hhi : g (6 + W_H_A6) = 6 + W_H_A6 := by
    dsimp only [g]; rw [plateau1D_A6_eq_zero_of_ge W_H_A6_pos le_rfl, mul_zero, zero_mul, add_zero]
  refine ⟨hA.1, ?_, ?_, hA.2.2.2⟩
  · calc -(10 + 2 * W_H_A6) = g (-(10 + 2 * W_H_A6)) := hlo.symm
      _ ≤ g (y 1) := hsm.monotone hA.2.1
  · calc g (y 1) ≤ g (6 + W_H_A6) := hsm.monotone hA.2.2.1
      _ = 6 + W_H_A6 := hhi

/-- Global smooth diffeomorphism `fingerHM_A6 : SphereS2 × SphereS2 → SphereS2 × SphereS2`
equal to `psiS2xS2_A6 ∘ fingerH_A6 ∘ psiInvS2xS2_A6` on `psiS2xS2_A6 '' fingerBox_A6` and `id` outside. -/
def fingerHM_A6 (p : SphereS2 × SphereS2) : SphereS2 × SphereS2 :=
  if p.1 ≠ southPoleS2_A7 ∧ p.2 ≠ southPoleS2_A7 then
    psiS2xS2_A6 (fingerH_A6 (psiInvS2xS2_A6 p))
  else p

lemma fingerHM_A6_psi (x : Euc4) : fingerHM_A6 (psiS2xS2_A6 x) = psiS2xS2_A6 (fingerH_A6 x) := by
  have hmem := (psiS2xS2_A6_mem_range_iff (psiS2xS2_A6 x)).mp ⟨x, rfl⟩
  unfold fingerHM_A6
  split_ifs
  rw [psiInvS2xS2_A6_psi]

lemma fingerHM_A6_eq_self_of_not_mem {p : SphereS2 × SphereS2}
    (hp : p ∉ psiS2xS2_A6 '' fingerBox_A6) : fingerHM_A6 p = p := by
  unfold fingerHM_A6; split_ifs with h
  · have hnot : psiInvS2xS2_A6 p ∉ fingerBox_A6 := fun hin =>
      hp ⟨psiInvS2xS2_A6 p, hin, psiS2xS2_A6_psiInv h.1 h.2⟩
    rw [fingerH_A6_eq_self_of_not_mem hnot, psiS2xS2_A6_psiInv h.1 h.2]
  · rfl

lemma fingerHM_A6_injective : Function.Injective fingerHM_A6 := by
  intro p q h
  by_cases hp : p ∈ psiS2xS2_A6 '' fingerBox_A6 <;> by_cases hq : q ∈ psiS2xS2_A6 '' fingerBox_A6
  · rcases hp with ⟨x, _, rfl⟩; rcases hq with ⟨y, _, rfl⟩
    rw [fingerHM_A6_psi, fingerHM_A6_psi] at h
    exact congrArg psiS2xS2_A6 (fingerH_A6_injective (psiS2xS2_A6_injective h))
  · rcases hp with ⟨x, hx, rfl⟩
    rw [fingerHM_A6_psi, fingerHM_A6_eq_self_of_not_mem hq] at h
    exact absurd (h ▸ ⟨fingerH_A6 x, fingerH_A6_maps_box hx, rfl⟩) hq
  · rcases hq with ⟨y, hy, rfl⟩
    rw [fingerHM_A6_eq_self_of_not_mem hp, fingerHM_A6_psi] at h
    exact absurd (h.symm ▸ ⟨fingerH_A6 y, fingerH_A6_maps_box hy, rfl⟩) hp
  · rwa [fingerHM_A6_eq_self_of_not_mem hp, fingerHM_A6_eq_self_of_not_mem hq] at h

lemma fingerHM_A6_contMDiff : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fingerHM_A6 := by
  intro p
  by_cases hp : p ∈ psiS2xS2_A6 '' fingerBox_A6
  · rcases hp with ⟨x, _, rfl⟩
    have hU : IsOpen (Set.range psiS2xS2_A6) := psiS2xS2_A6_isOpenEmbedding.isOpen_range
    have hev : fingerHM_A6 =ᶠ[𝓝 (psiS2xS2_A6 x)] (psiS2xS2_A6 ∘ fingerH_A6 ∘ psiInvS2xS2_A6) := by
      filter_upwards [hU.mem_nhds ⟨x, rfl⟩] with q hq
      rcases hq with ⟨y, rfl⟩
      change fingerHM_A6 (psiS2xS2_A6 y) = psiS2xS2_A6 (fingerH_A6 (psiInvS2xS2_A6 (psiS2xS2_A6 y)))
      rw [fingerHM_A6_psi, psiInvS2xS2_A6_psi]
    have hinv_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ psiInvS2xS2_A6 (psiS2xS2_A6 x) := by
      have he := s2xS2OrientChart_A6_mem_maximalAtlas true true
      have hmem : psiS2xS2_A6 x ∈ (s2xS2OrientChart_A6 true true).source :=
        (s2xS2OrientChart_A6 true true).map_target (by trivial)
      exact swap13CLE_A6.symm.contDiff.contMDiff.contMDiffAt.comp (psiS2xS2_A6 x)
        ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
          ((s2xS2OrientChart_A6 true true).open_source.mem_nhds hmem))
    have hcomp := (psiS2xS2_A6_contMDiff.contMDiffAt).comp (psiS2xS2_A6 x)
      ((fingerH_A6_contDiff.contMDiff.contMDiffAt).comp (psiS2xS2_A6 x) hinv_md)
    exact hcomp.congr_of_eventuallyEq hev
  · have hcl : IsClosed (psiS2xS2_A6 '' fingerBox_A6) :=
      (isCompact_fingerBox_A6.image psiS2xS2_A6_contMDiff.continuous).isClosed
    have hev : fingerHM_A6 =ᶠ[𝓝 p] id := by
      filter_upwards [hcl.isOpen_compl.mem_nhds hp] with q hq
      exact fingerHM_A6_eq_self_of_not_mem hq
    exact contMDiffAt_id.congr_of_eventuallyEq hev

lemma fingerHM_A6_bijective_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → SphereS2 × SphereS2} {x : E}
    (hf_md : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, Euc4)) ∞ f x)
    (hf_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (f x) ∘ f) x)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (fingerHM_A6 (f x)) ∘ (fingerHM_A6 ∘ f)) x) := by
  let p := f x
  let e₁ := chartAt Euc4 p
  let e₂ := chartAt Euc4 (fingerHM_A6 p)
  have he₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
  have he₂ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (fingerHM_A6 p)
  have hp₁ : p ∈ e₁.source := mem_chart_source Euc4 p
  have hp₂ : fingerHM_A6 p ∈ e₂.source := mem_chart_source Euc4 _
  have hev : (e₂ ∘ (fingerHM_A6 ∘ f)) =ᶠ[𝓝 x] ((e₂ ∘ fingerHM_A6 ∘ e₁.symm) ∘ (e₁ ∘ f)) := by
    filter_upwards [hf_md.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds hp₁)] with z hz
    change e₂ (fingerHM_A6 (f z)) = e₂ (fingerHM_A6 (e₁.symm (e₁ (f z))))
    rw [e₁.left_inv hz]
  have hf_diff : DifferentiableAt ℝ (e₁ ∘ f) x :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hp₁)).comp x hf_md)).differentiableAt (by simp)
  have hH_diff : DifferentiableAt ℝ (e₂ ∘ fingerHM_A6 ∘ e₁.symm) (e₁ p) := by
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_target.mem_nhds (e₁.map_source hp₁))
    have h2 := fingerHM_A6_contMDiff.contMDiffAt (x := e₁.symm (e₁ p))
    have h3 := (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt
      (x := fingerHM_A6 (e₁.symm (e₁ p))) (e₂.open_source.mem_nhds (by rwa [e₁.left_inv hp₁]))
    have h21 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fingerHM_A6 ∘ e₁.symm) (e₁ p) :=
      h2.comp (e₁ p) h1
    exact (contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ p) h21)).differentiableAt (by simp)
  rw [hev.fderiv_eq, fderiv_comp x (by simpa [p] using hH_diff) hf_diff]
  -- Show `fderiv ℝ (e₂ ∘ fingerHM_A6 ∘ e₁.symm) (e₁ p)` is bijective!
  have hH_bij : Function.Bijective (fderiv ℝ (e₂ ∘ fingerHM_A6 ∘ e₁.symm) (e₁ p)) := by
    by_cases hp : p ∈ psiS2xS2_A6 '' fingerBox_A6
    · rcases hp with ⟨y, _, hyEq⟩
      let eP := s2xS2OrientChart_A6 true true
      have heP := s2xS2OrientChart_A6_mem_maximalAtlas true true
      have hpeP : p ∈ eP.source := hyEq ▸ eP.map_target (by trivial)
      have hHpeP : fingerHM_A6 p ∈ eP.source := by
        rw [← hyEq, fingerHM_A6_psi]; exact eP.map_target (by trivial)
      have hU : IsOpen (e₁.target ∩ e₁.symm ⁻¹' eP.source) :=
        e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target eP.open_source
      have hmem : e₁ p ∈ e₁.target ∩ e₁.symm ⁻¹' eP.source :=
        ⟨e₁.map_source hp₁, by change e₁.symm (e₁ p) ∈ eP.source; rwa [e₁.left_inv hp₁]⟩
      have hevH : (e₂ ∘ fingerHM_A6 ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)]
          ((e₂ ∘ eP.symm) ∘ (swap13CLE_A6 ∘ fingerH_A6 ∘ swap13CLE_A6.symm) ∘ (eP ∘ e₁.symm)) := by
        filter_upwards [hU.mem_nhds hmem] with z hz
        have hq : e₁.symm z ∈ Set.range psiS2xS2_A6 :=
          (psiS2xS2_A6_mem_range_iff _).mpr hz.2
        rcases hq with ⟨w, hw⟩
        change e₂ (fingerHM_A6 (e₁.symm z)) =
          e₂ (eP.symm (swap13CLE_A6 (fingerH_A6 (swap13CLE_A6.symm (eP (e₁.symm z))))))
        rw [← hw, fingerHM_A6_psi]
        have hePw : eP (psiS2xS2_A6 w) = swap13CLE_A6 w := eP.right_inv (by trivial)
        rw [hePw, swap13CLE_A6.symm_apply_apply]; rfl
      have hbij_tr : ∀ (ea eb : OpenPartialHomeomorph (SphereS2 × SphereS2) Euc4)
          (hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2))
          (heb : eb ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2))
          (q : SphereS2 × SphereS2) (hqa : q ∈ ea.source) (hqb : q ∈ eb.source),
          Function.Bijective (fderiv ℝ (eb ∘ ea.symm) (ea q)) := fun ea eb hea heb q hqa hqb => by
        have hdet := chartTransition_det_ne_zero_A6 hea heb hqa hqb
        have hu : IsUnit ((fderiv ℝ (eb ∘ ea.symm) (ea q)).toLinearMap : Module.End ℝ Euc4) :=
          (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
        have hinj : Function.Injective (fderiv ℝ (eb ∘ ea.symm) (ea q)) := fun a b hab => by
          let invL : Euc4 →ₗ[ℝ] Euc4 := (hu.unit⁻¹ : (Module.End ℝ Euc4)ˣ).val
          have hmul : invL.comp (fderiv ℝ (eb ∘ ea.symm) (ea q)).toLinearMap = LinearMap.id := hu.unit.inv_mul
          exact (LinearMap.congr_fun hmul a).symm.trans ((congrArg invL hab).trans (LinearMap.congr_fun hmul b))
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hd1 : DifferentiableAt ℝ (eP ∘ e₁.symm) (e₁ p) := by
        have hcd := chartTransition_contDiffOn_A6 he₁ heP
        exact (hcd.differentiableOn (by simp)).differentiableAt
          ((e₁.symm ≫ₕ eP).open_source.mem_nhds ⟨e₁.map_source hp₁, by change e₁.symm (e₁ p) ∈ eP.source; rwa [e₁.left_inv hp₁]⟩)
      have hd2 : DifferentiableAt ℝ (swap13CLE_A6 ∘ fingerH_A6 ∘ swap13CLE_A6.symm) (eP p) :=
        (swap13CLE_A6.contDiff.comp (fingerH_A6_contDiff.comp swap13CLE_A6.symm.contDiff)).differentiable (by simp) _
      have hd3 : DifferentiableAt ℝ (e₂ ∘ eP.symm) (eP (fingerHM_A6 p)) := by
        have hcd := chartTransition_contDiffOn_A6 heP he₂
        exact (hcd.differentiableOn (by simp)).differentiableAt
          ((eP.symm ≫ₕ e₂).open_source.mem_nhds ⟨eP.map_source hHpeP, by change eP.symm (eP (fingerHM_A6 p)) ∈ e₂.source; rwa [eP.left_inv hHpeP]⟩)
      have hv1 : (eP ∘ e₁.symm) (e₁ p) = eP p := by change eP (e₁.symm (e₁ p)) = eP p; rw [e₁.left_inv hp₁]
      have hv2 : (swap13CLE_A6 ∘ fingerH_A6 ∘ swap13CLE_A6.symm) (eP p) = eP (fingerHM_A6 p) := by
        rw [← hyEq, fingerHM_A6_psi]
        change swap13CLE_A6 (fingerH_A6 (swap13CLE_A6.symm (eP (eP.symm (swap13CLE_A6 y))))) =
          eP (eP.symm (swap13CLE_A6 (fingerH_A6 y)))
        rw [eP.right_inv (by trivial), eP.right_inv (by trivial), swap13CLE_A6.symm_apply_apply]
      rw [hevH.fderiv_eq]
      have h23 : DifferentiableAt ℝ ((e₂ ∘ eP.symm) ∘ (swap13CLE_A6 ∘ fingerH_A6 ∘ swap13CLE_A6.symm)) (eP p) :=
        (hv2.symm ▸ hd3).comp (eP p) hd2
      have hfd1 := fderiv_comp (e₁ p) (hv1.symm ▸ h23) hd1
      change Function.Bijective (fderiv ℝ
        (((e₂ ∘ eP.symm) ∘ (swap13CLE_A6 ∘ fingerH_A6 ∘ swap13CLE_A6.symm)) ∘ (eP ∘ e₁.symm)) (e₁ p))
      rw [hfd1, hv1, fderiv_comp (eP p) (hv2.symm ▸ hd3) hd2, hv2]
      have hfd2 : fderiv ℝ (swap13CLE_A6 ∘ fingerH_A6 ∘ swap13CLE_A6.symm) (eP p) =
          swap13CLE_A6.toContinuousLinearMap.comp
            ((fderiv ℝ fingerH_A6 (swap13CLE_A6.symm (eP p))).comp swap13CLE_A6.symm.toContinuousLinearMap) := by
        rw [fderiv_comp (eP p) swap13CLE_A6.differentiableAt
          ((fingerH_A6_contDiff.comp swap13CLE_A6.symm.contDiff).differentiable (by simp) _),
          fderiv_comp (eP p) (fingerH_A6_contDiff.differentiable (by simp) _) swap13CLE_A6.symm.differentiableAt,
          swap13CLE_A6.hasFDerivAt.fderiv, swap13CLE_A6.symm.hasFDerivAt.fderiv]
      rw [hfd2]
      refine (hbij_tr eP e₂ heP he₂ (fingerHM_A6 p) hHpeP hp₂).comp ?_
      refine (swap13CLE_A6.bijective.comp ((fingerH_A6_bijective_fderiv _).comp swap13CLE_A6.symm.bijective)).comp ?_
      exact hbij_tr e₁ eP he₁ heP p hp₁ hpeP
    · have hcl : IsClosed (psiS2xS2_A6 '' fingerBox_A6) :=
        (isCompact_fingerBox_A6.image psiS2xS2_A6_contMDiff.continuous).isClosed
      have hHp : fingerHM_A6 p = p := fingerHM_A6_eq_self_of_not_mem hp
      have hevH : (e₂ ∘ fingerHM_A6 ∘ e₁.symm) =ᶠ[𝓝 (e₁ p)] id := by
        have hU : IsOpen (e₁.target ∩ e₁.symm ⁻¹' (psiS2xS2_A6 '' fingerBox_A6)ᶜ) :=
          e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target hcl.isOpen_compl
        have hmem : e₁ p ∈ e₁.target ∩ e₁.symm ⁻¹' (psiS2xS2_A6 '' fingerBox_A6)ᶜ :=
          ⟨e₁.map_source hp₁, by change e₁.symm (e₁ p) ∉ _; rwa [e₁.left_inv hp₁]⟩
        filter_upwards [hU.mem_nhds hmem] with z hz
        change e₂ (fingerHM_A6 (e₁.symm z)) = z
        rw [fingerHM_A6_eq_self_of_not_mem hz.2]
        have heq_chart : e₂ = e₁ := by dsimp only [e₂, e₁]; rw [hHp]
        rw [heq_chart, e₁.right_inv hz.1]
      rw [hevH.fderiv_eq, fderiv_id]; exact Function.bijective_id
  exact hH_bij.comp hf_bij

/-! ## Section 4 — `belt_A6`, `att0_A6`, `att_A6`, and `SmoothOuterCollarSystem` `collar_A6` -/

private lemma radNorm_mem_sphere_A6 {x : Euc 3} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ SphereS2 := by
  rw [SphereS2, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma contDiffOn_radNorm_A6 :
    ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => ‖p.1‖⁻¹ • p.1) annularSphereDomain := by
  intro p hp
  have hnorm : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => ‖q.1‖) p :=
    (contDiffAt_norm ℝ hp.1).comp p contDiffAt_fst
  have hinv : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => ‖q.1‖⁻¹) p :=
    (contDiffAt_inv (𝕜 := ℝ) (norm_ne_zero_iff.mpr hp.1)).comp p hnorm
  exact (hinv.smul contDiffAt_fst).contDiffWithinAt

/-- Shifted factor sphere `S² × {σ₊(c₀ + v₀, c₁ + v₁)}` (`swap = false`) or
`{σ₊(c₀ + v₀, c₁ + v₁)} × S²` (`swap = true`). -/
def mkShiftedFactorSphere_A6 (swap : Bool) (c : Euc 2) :
    AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  let hemi : Euc 2 → Euc 3 := fun v => sphereS2HemispherePlus (c + v)
  have hhemi_mem : ∀ v, hemi v ∈ SphereS2 := fun v => sphereS2HemispherePlus_mem_sphere (c + v)
  have hhemi_cd : ContDiff ℝ ∞ hemi := contDiff_sphereS2HemispherePlus.comp (contDiff_const.add contDiff_id)
  have hhemi_inj : Function.Injective hemi := fun u v h => by
    have h1 := congrArg (hemiInvA6 true) h
    change hemiInvA6 true (hemiFwdA6 true (c + u)) = hemiInvA6 true (hemiFwdA6 true (c + v)) at h1
    rw [hemiInvA6_hemiFwdA6 true (c + u), hemiInvA6_hemiFwdA6 true (c + v)] at h1
    exact add_left_cancel h1
  let frm : SphereS2 × ClosedD2 → SphereS2 × SphereS2 := fun p =>
    let q : SphereS2 := ⟨hemi p.2.1, hhemi_mem p.2.1⟩
    if swap then (q, p.1) else (p.1, q)
  have hfrm_cont : Continuous frm := by
    have hq : Continuous (fun p : SphereS2 × ClosedD2 => (⟨hemi p.2.1, hhemi_mem p.2.1⟩ : SphereS2)) :=
      Continuous.subtype_mk (hhemi_cd.continuous.comp (continuous_subtype_val.comp continuous_snd)) _
    dsimp only [frm]; split_ifs
    · exact hq.prodMk continuous_fst
    · exact continuous_fst.prodMk hq
  have hfrm_inj : Function.Injective frm := by
    rintro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ hEq
    dsimp only [frm] at hEq; split_ifs at hEq
    · exact Prod.ext (Prod.mk.inj hEq).2 (Subtype.ext (hhemi_inj (congrArg Subtype.val (Prod.mk.inj hEq).1)))
    · exact Prod.ext (Prod.mk.inj hEq).1 (Subtype.ext (hhemi_inj (congrArg Subtype.val (Prod.mk.inj hEq).2)))
  let ext : Euc 3 × Euc 2 → SphereS2 × SphereS2 := fun p =>
    if hx : p.1 ≠ 0 then
      let s1 : SphereS2 := ⟨‖p.1‖⁻¹ • p.1, radNorm_mem_sphere_A6 hx⟩
      let s2 : SphereS2 := ⟨hemi p.2, hhemi_mem p.2⟩
      if swap then (s2, s1) else (s1, s2)
    else (Core.northPoleS2, Core.northPoleS2)
  { framing := ⟨frm, hfrm_cont⟩
    disjoint_K := Set.disjoint_empty _
    locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => hfrm_inj h⟩
    extMap := ext
    contMDiffOn_extMap := by
      cases swap
      · exact contMDiffOn_S2xS2_of_euc3_A7 contDiffOn_radNorm_A6
          (hhemi_cd.comp contDiff_snd).contDiffOn
          (fun p hp => radNorm_mem_sphere_A6 hp.1) (fun p _ => hhemi_mem p.2) ext
          (fun p hp => by have hne : p.1 ≠ 0 := hp.1; dsimp only [ext]; rw [dite_eq_left hne]; exact ⟨rfl, rfl⟩)
      · exact contMDiffOn_S2xS2_of_euc3_A7
          (hhemi_cd.comp contDiff_snd).contDiffOn contDiffOn_radNorm_A6
          (fun p _ => hhemi_mem p.2) (fun p hp => radNorm_mem_sphere_A6 hp.1) ext
          (fun p hp => by have hne : p.1 ≠ 0 := hp.1; dsimp only [ext]; rw [dite_eq_left hne]; exact ⟨rfl, rfl⟩)
    extMap_eq := fun x v => by
      have hx : x.1 ≠ 0 := fun h0 => by
        have h1 := mem_sphere_zero_iff_norm.mp x.2; rw [h0, norm_zero] at h1; norm_num at h1
      dsimp only [ext, frm]; rw [dite_eq_left hx]; cases swap <;> simp [mem_sphere_zero_iff_norm.mp x.2] }

lemma mkShiftedFactorSphere_A6_framing_inj (swap : Bool) (c : Euc 2) :
    Function.Injective (mkShiftedFactorSphere_A6 swap c).framing := by
  rintro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ hEq
  have hinj : Function.Injective (fun v : Euc 2 => sphereS2HemispherePlus (c + v)) := fun u v h => by
    have h1 := congrArg (hemiInvA6 true) h
    change hemiInvA6 true (hemiFwdA6 true (c + u)) = hemiInvA6 true (hemiFwdA6 true (c + v)) at h1
    rw [hemiInvA6_hemiFwdA6 true (c + u), hemiInvA6_hemiFwdA6 true (c + v)] at h1
    exact add_left_cancel h1
  cases swap
  · change (x₁, (⟨sphereS2HemispherePlus (c + v₁.1), _⟩ : SphereS2)) =
      (x₂, (⟨sphereS2HemispherePlus (c + v₂.1), _⟩ : SphereS2)) at hEq
    exact Prod.ext (Prod.mk.inj hEq).1 (Subtype.ext (hinj (congrArg Subtype.val (Prod.mk.inj hEq).2)))
  · change ((⟨sphereS2HemispherePlus (c + v₁.1), _⟩ : SphereS2), x₁) =
      ((⟨sphereS2HemispherePlus (c + v₂.1), _⟩ : SphereS2), x₂) at hEq
    exact Prod.ext (Prod.mk.inj hEq).2 (Subtype.ext (hinj (congrArg Subtype.val (Prod.mk.inj hEq).1)))

lemma mkShiftedFactorSphere_A6_bijective_fderiv (swap : Bool) (c : Euc 2) (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((mkShiftedFactorSphere_A6 swap c).framing (x, v)) ∘
        annularSphereLocalFramedMap4D (mkShiftedFactorSphere_A6 swap c) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let g := mkShiftedFactorSphere_A6 swap c
  let p := g.framing (x, v)
  let a : Bool := decide (0 ≤ x.1 2)
  let e : OpenPartialHomeomorph (SphereS2 × SphereS2) Euc4 :=
    if swap then s2xS2OrientChart_A6 true a else s2xS2OrientChart_A6 a true
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := by
    dsimp only [e]; split_ifs <;> exact s2xS2OrientChart_A6_mem_maximalAtlas _ _
  have hx_ne : x ≠ hemiPoleA6 a := by
    by_cases h0 : 0 ≤ x.1 2
    · simp only [a, decide_eq_true_eq.mpr h0, hemiPoleA6]
      intro h; have h2 := congrArg (fun s : SphereS2 => s.1 2) h
      change x.1 2 = -1 at h2; linarith
    · simp only [a, decide_eq_false h0, hemiPoleA6]
      intro h; have h2 := congrArg (fun s : SphereS2 => s.1 2) h
      change x.1 2 = 1 at h2; linarith
  have hp_e : p ∈ e.source := by
    dsimp only [e, p, g, mkShiftedFactorSphere_A6]
    cases swap
    · exact ⟨hx_ne, hemiFwdA6_ne_pole true (c + v.1)⟩
    · exact ⟨hemiFwdA6_ne_pole true (c + v.1), hx_ne⟩
  let ec := chartAt Euc4 p
  have hec := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
  have hp_ec : p ∈ ec.source := mem_chart_source Euc4 p
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  have hpt : annularSphereLocalFramedMap4D g x z₀ = p := by
    dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D, z₀]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact g.extMap_eq x v
  -- In chart `e`, `e ∘ annularSphereLocalFramedMap4D g x` is an exact affine bijection!
  let T_aff : Euc4 → Euc4 := fun z =>
    if swap then euc2ProdToEuc4 (c + (euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
    else euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, c + (euc4ToEuc2Prod z).2)
  have he_comp : e ∘ annularSphereLocalFramedMap4D g x = T_aff := by
    funext z
    have hsp_eq : sphereLocalParam4D x (euc4ToEuc2Prod z).1 = hemiFwdA6 a (euc4ToEuc2Prod z).1 := by
      by_cases h0 : 0 ≤ x.1 2 <;> simp [sphereLocalParam4D, hemiFwdA6, a, h0]
    have hsp_ne : sphereLocalParam4D x (euc4ToEuc2Prod z).1 ≠ 0 := fun h0 => by
      have h1 := mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1)
      rw [h0, norm_zero] at h1; norm_num at h1
    have hnorm : ‖sphereLocalParam4D x (euc4ToEuc2Prod z).1‖⁻¹ • sphereLocalParam4D x (euc4ToEuc2Prod z).1 =
        hemiFwdA6 a (euc4ToEuc2Prod z).1 := by
      rw [mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere x _), inv_one, one_smul, hsp_eq]
    dsimp only [Function.comp_apply, annularSphereLocalFramedMap4D, annularLocalFramedMap4D, g,
      mkShiftedFactorSphere_A6, e, T_aff]
    rw [dite_eq_left hsp_ne]
    cases swap
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change euc2ProdToEuc4 (hemiInvA6 a (‖_‖⁻¹ • _), hemiInvA6 true (hemiFwdA6 true (c + _))) = _
      rw [hnorm, hemiInvA6_hemiFwdA6 a, hemiInvA6_hemiFwdA6 true]
    · simp only [↓reduceIte]
      change euc2ProdToEuc4 (hemiInvA6 true (hemiFwdA6 true (c + _)), hemiInvA6 a (‖_‖⁻¹ • _)) = _
      rw [hnorm, hemiInvA6_hemiFwdA6 a, hemiInvA6_hemiFwdA6 true]
  have hT_bij : Function.Bijective (fderiv ℝ T_aff z₀) := by
    let L : Euc4 ≃L[ℝ] Euc4 :=
      if swap then
        ({ toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
           invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
           left_inv := fun z => by simp [euc4ToEuc2Prod_euc2ProdToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]
           right_inv := fun z => by simp [euc4ToEuc2Prod_euc2ProdToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]
           map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
           map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl } : Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv
      else ContinuousLinearEquiv.refl ℝ Euc4
    let shift : Euc4 := if swap then euc2ProdToEuc4 (c, 0) else euc2ProdToEuc4 (0, c)
    have hTeq : T_aff = fun z => shift + L z := by
      funext z; dsimp only [T_aff, L, shift]; cases swap
      · ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
      · ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
    have hfd : HasFDerivAt T_aff L.toContinuousLinearMap z₀ := by
      rw [hTeq]
      have h := (hasFDerivAt_const shift z₀).add L.hasFDerivAt
      have hfn : (fun z : Euc4 => shift + L z) = (fun _ : Euc4 => shift) + ⇑L := rfl
      rw [hfn, ← zero_add L.toContinuousLinearMap]; exact h
    rw [hfd.fderiv]; exact L.bijective
  -- Transfer from `e` to `ec = chartAt Euc4 p`!
  have hev : (ec ∘ annularSphereLocalFramedMap4D g x) =ᶠ[𝓝 z₀] ((ec ∘ e.symm) ∘ T_aff) := by
    have hU : IsOpen (e.symm ≫ₕ ec).source := (e.symm ≫ₕ ec).open_source
    have hT_cont : Continuous T_aff := by
      dsimp only [T_aff]; cases swap
      · exact euc2ProdCLE_A6.continuous.comp ((continuous_fst.comp euc2ProdCLE_A6.symm.continuous).prodMk
          (continuous_const.add (continuous_snd.comp euc2ProdCLE_A6.symm.continuous)))
      · exact euc2ProdCLE_A6.continuous.comp ((continuous_const.add (continuous_snd.comp euc2ProdCLE_A6.symm.continuous)).prodMk
          (continuous_fst.comp euc2ProdCLE_A6.symm.continuous))
    have hTz₀ : T_aff z₀ = e p := by
      have := congrFun he_comp z₀; dsimp only [Function.comp_apply] at this; rw [← this, hpt]
    have hmem : T_aff z₀ ∈ e.target := by rw [hTz₀]; exact e.map_source hp_e
    filter_upwards [hT_cont.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hmem)] with z hz
    have hEz : e (annularSphereLocalFramedMap4D g x z) = T_aff z := congrFun he_comp z
    have hsrc : annularSphereLocalFramedMap4D g x z ∈ e.source := by
      have hsp_ne : sphereLocalParam4D x (euc4ToEuc2Prod z).1 ≠ 0 := fun h0 => by
        have h1 := mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1)
        rw [h0, norm_zero] at h1; norm_num at h1
      have hsp_eq : sphereLocalParam4D x (euc4ToEuc2Prod z).1 = hemiFwdA6 a (euc4ToEuc2Prod z).1 := by
        by_cases h0 : 0 ≤ x.1 2 <;> simp [sphereLocalParam4D, hemiFwdA6, a, h0]
      have hnorm : ‖sphereLocalParam4D x (euc4ToEuc2Prod z).1‖⁻¹ • sphereLocalParam4D x (euc4ToEuc2Prod z).1 =
          hemiFwdA6 a (euc4ToEuc2Prod z).1 := by
        rw [mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere x _), inv_one, one_smul, hsp_eq]
      dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D, g, mkShiftedFactorSphere_A6, e]
      rw [dite_eq_left hsp_ne]
      cases swap
      · refine ⟨?_, hemiFwdA6_ne_pole true _⟩
        intro hEq; exact hemiFwdA6_ne_pole a (euc4ToEuc2Prod z).1 (Subtype.ext (hnorm.symm.trans (congrArg Subtype.val hEq)))
      · refine ⟨hemiFwdA6_ne_pole true _, ?_⟩
        intro hEq; exact hemiFwdA6_ne_pole a (euc4ToEuc2Prod z).1 (Subtype.ext (hnorm.symm.trans (congrArg Subtype.val hEq)))
    change ec (annularSphereLocalFramedMap4D g x z) = ec (e.symm (T_aff z))
    rw [← hEz, e.left_inv hsrc]
  have hTz₀ : T_aff z₀ = e p := by
    have := congrFun he_comp z₀; dsimp only [Function.comp_apply] at this; rw [← this, hpt]
  have hd_tr : DifferentiableAt ℝ (ec ∘ e.symm) (T_aff z₀) := by
    rw [hTz₀]
    have hcd := chartTransition_contDiffOn_A6 he hec
    exact (hcd.differentiableOn (by simp)).differentiableAt
      ((e.symm ≫ₕ ec).open_source.mem_nhds ⟨e.map_source hp_e, by change e.symm (e p) ∈ ec.source; rwa [e.left_inv hp_e]⟩)
  have hd_T : DifferentiableAt ℝ T_aff z₀ := by
    have hT_cd : ContDiff ℝ ∞ T_aff := by
      dsimp only [T_aff]; cases swap
      · exact euc2ProdCLE_A6.contDiff.comp ((contDiff_fst.comp euc2ProdCLE_A6.symm.contDiff).prodMk
          (contDiff_const.add (contDiff_snd.comp euc2ProdCLE_A6.symm.contDiff)))
      · exact euc2ProdCLE_A6.contDiff.comp ((contDiff_const.add (contDiff_snd.comp euc2ProdCLE_A6.symm.contDiff)).prodMk
          (contDiff_fst.comp euc2ProdCLE_A6.symm.contDiff))
    exact hT_cd.differentiable (by simp) z₀
  rw [hev.fderiv_eq, fderiv_comp z₀ hd_tr hd_T, hTz₀]
  have hdet := chartTransition_det_ne_zero_A6 he hec hp_e hp_ec
  have hu : IsUnit ((fderiv ℝ (ec ∘ e.symm) (e p)).toLinearMap : Module.End ℝ Euc4) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective (fderiv ℝ (ec ∘ e.symm) (e p)) := fun a b hab => by
    let invL : Euc4 →ₗ[ℝ] Euc4 := (hu.unit⁻¹ : (Module.End ℝ Euc4)ˣ).val
    have hmul : invL.comp (fderiv ℝ (ec ∘ e.symm) (e p)).toLinearMap = LinearMap.id := hu.unit.inv_mul
    exact (LinearMap.congr_fun hmul a).symm.trans ((congrArg invL hab).trans (LinearMap.congr_fun hmul b))
  have hbij_tr : Function.Bijective (fderiv ℝ (ec ∘ e.symm) (e p)) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact hbij_tr.comp hT_bij

/-- Belt sphere `belt_A6 = S² × {σ₊(1, 0)}`: inside `psiS2xS2_A6(Euc4)` it is `{x₁ = 1 ∧ x₂ = 0}`. -/
def belt_A6 : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  mkShiftedFactorSphere_A6 false (WithLp.toLp 2 ![1, 0])

/-- Pre-finger-move attaching sphere `att0_A6 = {σ₊(4, 0)} × S²`: inside `psiS2xS2_A6(Euc4)` it is `{x₀ = 4 ∧ x₃ = 0}`. -/
def att0_A6 : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
  mkShiftedFactorSphere_A6 true (WithLp.toLp 2 ![4, 0])

/-- Post-finger-move attaching sphere `att_A6 = fingerHM_A6 ∘ att0_A6`. -/
def att_A6 : AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ where
  framing := ⟨fingerHM_A6 ∘ att0_A6.framing, fingerHM_A6_contMDiff.continuous.comp att0_A6.framing.continuous⟩
  disjoint_K := Set.disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    mkShiftedFactorSphere_A6_framing_inj true (WithLp.toLp 2 ![4, 0]) (fingerHM_A6_injective h)⟩
  extMap := fingerHM_A6 ∘ att0_A6.extMap
  contMDiffOn_extMap := fingerHM_A6_contMDiff.comp_contMDiffOn att0_A6.contMDiffOn_extMap
  extMap_eq := fun x v => congrArg fingerHM_A6 (att0_A6.extMap_eq x v)

lemma belt_A6_core (w : SphereS2) :
    belt_A6.core w = (w, ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![1, 0]), sphereS2HemispherePlus_mem_sphere _⟩) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change sphereS2HemispherePlus (WithLp.toLp 2 ![1, 0] + 0) = _
  rw [add_zero]

lemma att0_A6_core (w : SphereS2) :
    att0_A6.core w = (⟨sphereS2HemispherePlus (WithLp.toLp 2 ![4, 0]), sphereS2HemispherePlus_mem_sphere _⟩, w) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change sphereS2HemispherePlus (WithLp.toLp 2 ![4, 0] + 0) = _
  rw [add_zero]

lemma att_A6_core (w : SphereS2) : att_A6.core w = fingerHM_A6 (att0_A6.core w) := rfl

lemma belt_A6_core_inj : Function.Injective belt_A6.core := fun _ _ h =>
  (Prod.mk.inj (mkShiftedFactorSphere_A6_framing_inj false _ h)).1

lemma att_A6_framing_inj : Function.Injective att_A6.framing := fun _ _ h =>
  mkShiftedFactorSphere_A6_framing_inj true _ (fingerHM_A6_injective h)

lemma att_A6_core_inj : Function.Injective att_A6.core := fun _ _ h =>
  (Prod.mk.inj (att_A6_framing_inj h)).1

lemma att_A6_bijective_fderiv (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (att_A6.framing (x, v)) ∘ annularSphereLocalFramedMap4D att_A6 x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  have h1 : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (att0_A6.framing (x, v)) ∘ annularSphereLocalFramedMap4D att0_A6 x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) :=
    mkShiftedFactorSphere_A6_bijective_fderiv true (WithLp.toLp 2 ![4, 0]) x v
  have hmd := (contMDiff_annularSphereLocalFramedMap4D att0_A6 x).contMDiffAt
    (x := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))
  have hpt : annularSphereLocalFramedMap4D att0_A6 x (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) =
      att0_A6.framing (x, v) := by
    dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact att0_A6.extMap_eq x v
  have h1' : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (annularSphereLocalFramedMap4D att0_A6 x
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) ∘ annularSphereLocalFramedMap4D att0_A6 x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    rw [hpt]; exact h1
  have hres := fingerHM_A6_bijective_fderiv hmd h1'
  rw [hpt] at hres
  exact hres

lemma psi_mem_belt_A6_iff (x : Euc4) :
    psiS2xS2_A6 x ∈ Set.range belt_A6.core ↔ x 1 = 1 ∧ x 2 = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    rw [belt_A6_core, psiS2xS2_A6_apply] at hw
    have h2 := congrArg (fun p : SphereS2 × SphereS2 => hemiInvA6 true p.2.1) hw
    change hemiInvA6 true (hemiFwdA6 true (WithLp.toLp 2 ![1, 0])) =
      hemiInvA6 true (hemiFwdA6 true (WithLp.toLp 2 ![x 1, x 2])) at h2
    rw [hemiInvA6_hemiFwdA6 true, hemiInvA6_hemiFwdA6 true] at h2
    exact ⟨(congrArg (fun v : Euc 2 => v 0) h2).symm, (congrArg (fun v : Euc 2 => v 1) h2).symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨sphereS2HemispherePlus (WithLp.toLp 2 ![x 0, x 3]), sphereS2HemispherePlus_mem_sphere _⟩, ?_⟩
    rw [belt_A6_core, psiS2xS2_A6_apply]
    refine Prod.ext rfl (Subtype.ext ?_)
    congr 1; ext i; fin_cases i <;> simp [h1, h2]

lemma att_A6_extMap_psi (y x₂ u₀ u₁ : ℝ) :
    att_A6.extMap (sphereS2HemispherePlus (WithLp.toLp 2 ![y, x₂]), WithLp.toLp 2 ![u₀, u₁]) =
      psiS2xS2_A6 (fingerH_A6 (WithLp.toLp 2 ![4 + u₀, y, x₂, u₁])) := by
  change fingerHM_A6 (att0_A6.extMap (sphereS2HemispherePlus (WithLp.toLp 2 ![y, x₂]), WithLp.toLp 2 ![u₀, u₁])) = _
  rw [← fingerHM_A6_psi]
  congr 1
  have hne : sphereS2HemispherePlus (WithLp.toLp 2 ![y, x₂]) ≠ 0 := fun h0 => by
    have h1 := mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere (WithLp.toLp 2 ![y, x₂]))
    rw [h0, norm_zero] at h1; norm_num at h1
  have hnorm : ‖sphereS2HemispherePlus (WithLp.toLp 2 ![y, x₂])‖⁻¹ •
      sphereS2HemispherePlus (WithLp.toLp 2 ![y, x₂]) =
      sphereS2HemispherePlus (WithLp.toLp 2 ![y, x₂]) := by
    rw [mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere _), inv_one, one_smul]
  dsimp only [att0_A6, mkShiftedFactorSphere_A6]
  rw [dite_eq_left hne, psiS2xS2_A6_apply]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · apply congrArg sphereS2HemispherePlus; ext i; fin_cases i <;> simp
  · exact hnorm

/-- Exact formula for `att_A6.extMap` near the arch (`y ∈ [-9/2, -5/2]`, `|4 + u₀| ≤ 10`, `x₂² + u₁² ≤ 4`, `|2(y+7/2)+u₀| ≤ 2`). -/
lemma att_A6_extMap_near_arch {y x₂ u₀ u₁ : ℝ}
    (hy_lo : -9 / 2 ≤ y) (hy_hi : y ≤ -5 / 2)
    (hu0 : |4 + u₀| ≤ 10) (hx2u1 : x₂ ^ 2 + u₁ ^ 2 ≤ 4)
    (hx0A : |2 * (y + 7 / 2) + u₀| ≤ 2) :
    att_A6.extMap (sphereS2HemispherePlus (WithLp.toLp 2 ![y, x₂]), WithLp.toLp 2 ![u₀, u₁]) =
      psiS2xS2_A6 (WithLp.toLp 2 ![
        2 * (y + 7 / 2) + u₀,
        2 - u₀ / 2 - 2 * (2 * (y + 7 / 2) + u₀) ^ 2,
        x₂, u₁]) := by
  rw [att_A6_extMap_psi]
  congr 1
  have hρ : fingerRho_A6 x₂ u₁ = 1 := fingerRho_A6_eq_one hx2u1
  have hα : plateau1D_A6 (-10) 10 W_H_A6 (4 + u₀) = 1 :=
    plateau1D_A6_eq_one W_H_A6_pos (abs_le.mp hu0).1 (abs_le.mp hu0).2
  have hφ : fingerPhi_A6 y = -3 - 2 * y := fingerPhi_A6_mid hy_lo hy_hi
  have hA : fingerHA_A6 (WithLp.toLp 2 ![4 + u₀, y, x₂, u₁]) =
      WithLp.toLp 2 ![2 * (y + 7 / 2) + u₀, y, x₂, u₁] := by
    ext i; fin_cases i
    · change (4 + u₀) - fingerRho_A6 x₂ u₁ * plateau1D_A6 (-10) 10 W_H_A6 (4 + u₀) * fingerPhi_A6 y =
        2 * (y + 7 / 2) + u₀
      rw [hρ, hα, hφ]; ring
    · rfl
    · rfl
    · rfl
  unfold fingerH_A6; rw [hA]
  have hμ : plateau1D_A6 (-6) 6 W_H_A6 y = 1 :=
    plateau1D_A6_eq_one W_H_A6_pos (by linarith) (by linarith)
  have hg : fingerG_A6 (2 * (y + 7 / 2) + u₀) =
      11 / 2 - (2 * (y + 7 / 2) + u₀) / 2 - 2 * (2 * (y + 7 / 2) + u₀) ^ 2 :=
    fingerG_A6_mid hx0A
  ext i; fin_cases i
  · rfl
  · change y + fingerRho_A6 x₂ u₁ * plateau1D_A6 (-6) 6 W_H_A6 y * fingerG_A6 (2 * (y + 7 / 2) + u₀) =
      2 - u₀ / 2 - 2 * (2 * (y + 7 / 2) + u₀) ^ 2
    rw [hρ, hμ, hg]; ring
  · rfl
  · rfl

/-- Outside `y ≥ 6 + W_H_A6`, `fingerH_A6 = id` so `att_A6.extMap` is literally `att0_A6.extMap`. -/
lemma att_A6_extMap_of_y_ge {y x₂ u₀ u₁ : ℝ} (hy : 6 + W_H_A6 < y) :
    att_A6.extMap (sphereS2HemispherePlus (WithLp.toLp 2 ![y, x₂]), WithLp.toLp 2 ![u₀, u₁]) =
      psiS2xS2_A6 (WithLp.toLp 2 ![4 + u₀, y, x₂, u₁]) := by
  rw [att_A6_extMap_psi]
  congr 1
  exact fingerH_A6_eq_self_of_not_mem (fun h => by have h1 : y ≤ 6 + W_H_A6 := h.2.2.1; linarith)

lemma att_A6_extMap_x2_coord (y x₂ u₀ u₁ : ℝ) :
    psiInvS2xS2_A6 (att_A6.extMap (sphereS2HemispherePlus (WithLp.toLp 2 ![y, x₂]), WithLp.toLp 2 ![u₀, u₁])) 2 = x₂ := by
  rw [att_A6_extMap_psi, psiInvS2xS2_A6_psi]; rfl

lemma fingerH_A6_x2_coord (x : Euc4) : fingerH_A6 x 2 = x 2 := rfl
lemma fingerH_A6_x3_coord (x : Euc4) : fingerH_A6 x 3 = x 3 := rfl

/-- Exact sharp box bounds on `whitneyModelOuterThickOpen`: `|x₀| < 2`, `|x₁| < 4`, `x₂² + x₃² < 2`. -/
lemma whitneyModelOuterThickOpen_sharp_bounds_A6 {x : Euc4} (hx : x ∈ whitneyModelOuterThickOpen) :
    |x 0| < 2 ∧ |x 1| < 4 ∧ x 2 ^ 2 + x 3 ^ 2 < 2 := by
  rcases hx with ⟨⟨θ, v⟩, ⟨_, hv⟩, rfl⟩
  have hv0 : |v 0| < 1 + 1 / 64 := lt_of_le_of_lt (le_max_left _ _) hv
  have hv23 : Real.sqrt (v 1 ^ 2 + v 2 ^ 2) < 1 + 1 / 64 := lt_of_le_of_lt (le_max_right _ _) hv
  have hr0 : 0 < whitneyCollarRad θ (v 0) := whitneyCollarRad_pos (abs_lt.mp hv0).1.le
  have hro := whitneyROut_bounds θ
  have hgpos : 0 < whitneyRecGauge θ := by linarith [(whitneyRecGauge_bounds θ).1]
  have hr_lt : whitneyCollarRad θ (v 0) < (1 + 1 / 128) * whitneyROut θ := by
    unfold whitneyCollarRad
    have hv0_hi : v 0 < 1 + 1 / 64 := (abs_lt.mp hv0).2
    nlinarith [hro.1]
  have hθ0_ro : |θ.1 0| * whitneyROut θ ≤ 3 / 2 := by
    unfold whitneyROut
    rw [mul_one_div, div_le_iff₀ hgpos]
    have h1 : |θ.1 0| / (3 / 2 : ℝ) ≤ whitneyRecGauge θ := le_max_left _ _
    rw [div_le_iff₀ (by norm_num)] at h1; linarith
  have hθ1_pos_ro : θ.1 1 * whitneyROut θ ≤ 3 / 2 := by
    unfold whitneyROut
    rw [mul_one_div, div_le_iff₀ hgpos]
    have h1 : θ.1 1 / (3 / 2 : ℝ) ≤ whitneyRecGauge θ := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ (by norm_num)] at h1; linarith
  have hθ1_neg_ro : -(θ.1 1) * whitneyROut θ ≤ 9 / 2 := by
    unfold whitneyROut
    rw [mul_one_div, div_le_iff₀ hgpos]
    have h1 : -(θ.1 1) / (9 / 2 : ℝ) ≤ whitneyRecGauge θ := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ (by norm_num)] at h1; linarith
  refine ⟨?_, ?_, ?_⟩
  · change |whitneyCollarRad θ (v 0) * θ.1 0| < 2
    rw [abs_mul, abs_of_pos hr0]
    have hle : whitneyCollarRad θ (v 0) * |θ.1 0| ≤ (1 + 1 / 128) * whitneyROut θ * |θ.1 0| :=
      mul_le_mul_of_nonneg_right hr_lt.le (abs_nonneg _)
    nlinarith [hθ0_ro]
  · change |3 / 2 + whitneyCollarRad θ (v 0) * θ.1 1| < 4
    rw [abs_lt]; constructor
    · by_cases h1 : 0 ≤ θ.1 1
      · nlinarith [mul_nonneg hr0.le h1]
      · push Not at h1
        have hpos : 0 < -(θ.1 1) := by linarith
        have hmul : whitneyCollarRad θ (v 0) * (-(θ.1 1)) < (1 + 1 / 128) * whitneyROut θ * (-(θ.1 1)) :=
          mul_lt_mul_of_pos_right hr_lt hpos
        nlinarith [hθ1_neg_ro]
    · by_cases h1 : 0 ≤ θ.1 1
      · have hmul : whitneyCollarRad θ (v 0) * θ.1 1 ≤ (1 + 1 / 128) * whitneyROut θ * θ.1 1 :=
          mul_le_mul_of_nonneg_right hr_lt.le h1
        nlinarith [hθ1_pos_ro]
      · push Not at h1; nlinarith [mul_nonpos_of_nonneg_of_nonpos hr0.le h1.le]
  · change v 1 ^ 2 + v 2 ^ 2 < 2
    have hsq := Real.sq_sqrt (show 0 ≤ v 1 ^ 2 + v 2 ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (v 1 ^ 2 + v 2 ^ 2)]

lemma psi_mem_att_A6_in_box_iff {x : Euc4} (hx0 : |x 0| < 2) (hx1 : |x 1| < 4) (hx23 : x 2 ^ 2 + x 3 ^ 2 < 4) :
    psiS2xS2_A6 x ∈ Set.range att_A6.core ↔ x 1 = 2 - 2 * x 0 ^ 2 ∧ x 3 = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    rw [att_A6_core] at hw
    -- `w` cannot be `southPoleS2_A7` because `fingerHM_A6` fixes `(σ₊(4,0), S)` which is outside `range psiS2xS2_A6`!
    have hw_ne : w ≠ southPoleS2_A7 := by
      intro hS; subst hS
      rw [att0_A6_core] at hw
      have hp_not : (⟨sphereS2HemispherePlus (WithLp.toLp 2 ![4, 0]), sphereS2HemispherePlus_mem_sphere _⟩,
          southPoleS2_A7) ∉ psiS2xS2_A6 '' fingerBox_A6 := by
        rintro ⟨z, _, hz⟩
        have hmem := (psiS2xS2_A6_mem_range_iff _).mp ⟨z, hz⟩
        exact hmem.2 rfl
      rw [fingerHM_A6_eq_self_of_not_mem hp_not] at hw
      exact ((psiS2xS2_A6_mem_range_iff _).mp ⟨x, hw.symm⟩).2 rfl
    let q := hemiInvA6 true w.1
    have hw_eq : w = ⟨sphereS2HemispherePlus q, sphereS2HemispherePlus_mem_sphere q⟩ :=
      Subtype.ext (hemiFwdA6_hemiInvA6 true hw_ne).symm
    have hatt_eq : fingerHM_A6 (att0_A6.core w) =
        psiS2xS2_A6 (fingerH_A6 (WithLp.toLp 2 ![4, q 0, q 1, 0])) := by
      have h0 : att0_A6.core w = psiS2xS2_A6 (WithLp.toLp 2 ![4, q 0, q 1, 0]) := by
        rw [att0_A6_core, hw_eq, psiS2xS2_A6_apply]
        refine Prod.ext rfl (Subtype.ext ?_); apply congrArg sphereS2HemispherePlus; ext i; fin_cases i <;> rfl
      rw [h0, fingerHM_A6_psi]
    rw [hatt_eq] at hw
    have hxEq : fingerH_A6 (WithLp.toLp 2 ![4, q 0, q 1, 0]) = x := psiS2xS2_A6_injective hw
    have hx3 : x 3 = 0 := by
      have := congrArg (fun z : Euc4 => z 3) hxEq; simpa [fingerH_A6_x3_coord] using this.symm
    have hq1 : q 1 = x 2 := by
      have := congrArg (fun z : Euc4 => z 2) hxEq; simpa [fingerH_A6_x2_coord] using this
    have hρ : fingerRho_A6 (q 1) 0 = 1 := fingerRho_A6_eq_one (by rw [hq1]; linarith [sq_nonneg (x 3)])
    have hα : plateau1D_A6 (-10) 10 W_H_A6 4 = 1 := plateau1D_A6_eq_one W_H_A6_pos (by norm_num) (by norm_num)
    have hx0_eq : 4 - fingerPhi_A6 (q 0) = x 0 := by
      have := congrArg (fun z : Euc4 => z 0) hxEq
      change (fingerHA_A6 (WithLp.toLp 2 ![4, q 0, q 1, 0])) 0 = x 0 at this
      simp only [fingerHA_A6, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
      rw [hρ, hα, one_mul, one_mul] at this; exact this
    have hx1_eq : q 0 + plateau1D_A6 (-6) 6 W_H_A6 (q 0) * fingerG_A6 (x 0) = x 1 := by
      have := congrArg (fun z : Euc4 => z 1) hxEq
      simp only [fingerH_A6, fingerHB_A6, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      have hA0 : fingerHA_A6 (WithLp.toLp 2 ![4, q 0, q 1, 0]) 0 = x 0 := by
        simp only [fingerHA_A6, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hρ, hα, one_mul, one_mul]; exact hx0_eq
      rw [hA0] at this
      change q 0 + fingerRho_A6 (q 1) 0 * plateau1D_A6 (-6) 6 W_H_A6 (q 0) * fingerG_A6 (x 0) = x 1 at this
      rw [hρ, one_mul] at this; exact this
    -- Prove `q 0 ∈ [-9/2, -5/2]` by ruling out all other regions!
    have hq0_hi : q 0 ≤ -5 / 2 := by
      by_contra hgt; push Not at hgt
      have hφ2 := fingerPhi_A6_le_two_of_ge hgt.le
      have := (abs_lt.mp hx0).2; linarith
    have hq0_lo : -9 / 2 ≤ q 0 := by
      by_contra hlt; push Not at hlt
      by_cases hfar : -(10 + W_H_A6) ≤ q 0
      · have hφ6 := fingerPhi_A6_ge_six_of_mid hfar hlt.le
        have := (abs_lt.mp hx0).1; linarith
      · push Not at hfar
        have hμ0 : plateau1D_A6 (-6) 6 W_H_A6 (q 0) = 0 :=
          plateau1D_A6_eq_zero_of_le W_H_A6_pos (by linarith [W_H_A6_pos])
        rw [hμ0, zero_mul, add_zero] at hx1_eq
        have := (abs_lt.mp hx1).1; linarith [W_H_A6_ge_ten]
    have hφ_mid : fingerPhi_A6 (q 0) = -3 - 2 * q 0 := fingerPhi_A6_mid hq0_lo hq0_hi
    have hμ_mid : plateau1D_A6 (-6) 6 W_H_A6 (q 0) = 1 :=
      plateau1D_A6_eq_one W_H_A6_pos (by linarith) (by linarith)
    have hg_mid : fingerG_A6 (x 0) = 11 / 2 - x 0 / 2 - 2 * x 0 ^ 2 := fingerG_A6_mid hx0.le
    rw [hφ_mid] at hx0_eq
    rw [hμ_mid, one_mul, hg_mid] at hx1_eq
    exact ⟨by linarith, hx3⟩
  · rintro ⟨hx1_eq, hx3_eq⟩
    let y : ℝ := x 0 / 2 - 7 / 2
    have hy_lo : -9 / 2 ≤ y := by have := (abs_lt.mp hx0).1; dsimp only [y]; linarith
    have hy_hi : y ≤ -5 / 2 := by have := (abs_lt.mp hx0).2; dsimp only [y]; linarith
    refine ⟨⟨sphereS2HemispherePlus (WithLp.toLp 2 ![y, x 2]), sphereS2HemispherePlus_mem_sphere _⟩, ?_⟩
    have h0 : att_A6.core ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![y, x 2]), sphereS2HemispherePlus_mem_sphere _⟩ =
        att_A6.extMap (sphereS2HemispherePlus (WithLp.toLp 2 ![y, x 2]), WithLp.toLp 2 ![0, 0]) := by
      have hz0 : (0 : Euc 2) = WithLp.toLp 2 ![0, 0] := by ext i; fin_cases i <;> rfl
      rw [← hz0]
      exact (att_A6.extMap_eq ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![y, x 2]),
        sphereS2HemispherePlus_mem_sphere _⟩ ⟨0, mem_closedBall_self zero_le_one⟩).symm
    rw [h0, att_A6_extMap_near_arch hy_lo hy_hi (by norm_num) (by linarith [sq_nonneg (x 3)])
      (by have : 2 * (y + 7 / 2) + 0 = x 0 := by dsimp only [y]; ring
          rw [this]; exact hx0.le)]
    congr 1; ext i; fin_cases i
    · dsimp only [y]; simp; ring
    · dsimp only [y]; simp; linarith
    · simp
    · simp [hx3_eq]

/-- Distinguished diagonal intersection point `p_A6 = Ψ(4, 1, 0, 0) ∈ att_A6.core ∩ belt_A6.core`. -/
def p_A6 : SphereS2 × SphereS2 := psiS2xS2_A6 (WithLp.toLp 2 ![4, 1, 0, 0])

lemma p_A6_mem_inter : p_A6 ∈ Set.range att_A6.core ∩ Set.range belt_A6.core := by
  refine ⟨?_, (psi_mem_belt_A6_iff _).mpr ⟨rfl, rfl⟩⟩
  refine ⟨⟨sphereS2HemispherePlus (WithLp.toLp 2 ![1, 0]), sphereS2HemispherePlus_mem_sphere _⟩, ?_⟩
  have h0 : att_A6.core ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![1, 0]), sphereS2HemispherePlus_mem_sphere _⟩ =
      psiS2xS2_A6 (fingerH_A6 (WithLp.toLp 2 ![4, 1, 0, 0])) := by
    rw [att_A6_core, att0_A6_core, ← fingerHM_A6_psi]; rfl
  rw [h0]; unfold p_A6; congr 1
  have hA : fingerHA_A6 (WithLp.toLp 2 ![4, 1, 0, 0]) = WithLp.toLp 2 ![4, 1, 0, 0] := by
    ext i; fin_cases i
    · change 4 - fingerRho_A6 0 0 * plateau1D_A6 (-10) 10 W_H_A6 4 * fingerPhi_A6 1 = 4
      rw [fingerPhi_A6_eq_zero_of_ge (by norm_num)]; ring
    · rfl
    · rfl
    · rfl
  unfold fingerH_A6; rw [hA]
  ext i; fin_cases i
  · rfl
  · change 1 + fingerRho_A6 0 0 * plateau1D_A6 (-6) 6 W_H_A6 1 * fingerG_A6 4 = 1
    rw [fingerG_A6_eq_zero_of_sq_ge (by norm_num)]; ring
  · rfl
  · rfl

/-- Global mixed intersection classification: `att_A6.core ∩ belt_A6.core` consists ONLY of `p_A6`
and the two excess collar crossings `Ψ(±√(1/2), 1, 0, 0) ∈ Ψ '' whitneyModelOuterCollar`! -/
lemma att_inter_belt_A6 {m : SphereS2 × SphereS2}
    (hm : m ∈ Set.range att_A6.core ∩ Set.range belt_A6.core) (hne : m ≠ p_A6) :
    m ∈ psiS2xS2_A6 '' whitneyModelOuterCollar := by
  rcases hm with ⟨⟨wA, hwA⟩, ⟨wB, hwB0⟩⟩
  have hwB := hwB0
  rw [belt_A6_core] at hwB
  rw [att_A6_core, att0_A6_core] at hwA
  have hwA_ne : wA ≠ southPoleS2_A7 := by
    intro hS; subst hS
    have hnot : (⟨sphereS2HemispherePlus (WithLp.toLp 2 ![4, 0]), sphereS2HemispherePlus_mem_sphere _⟩,
        southPoleS2_A7) ∉ psiS2xS2_A6 '' fingerBox_A6 := by
      rintro ⟨z, _, hz⟩; exact ((psiS2xS2_A6_mem_range_iff _).mp ⟨z, hz⟩).2 rfl
    rw [fingerHM_A6_eq_self_of_not_mem hnot] at hwA
    have h2 : southPoleS2_A7 = ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![1, 0]), sphereS2HemispherePlus_mem_sphere _⟩ :=
      congrArg Prod.snd (hwA.trans hwB.symm)
    exact hemiFwdA6_ne_pole true (WithLp.toLp 2 ![1, 0]) h2.symm
  let q := hemiInvA6 true wA.1
  have hwA_eq : wA = ⟨sphereS2HemispherePlus q, sphereS2HemispherePlus_mem_sphere q⟩ :=
    Subtype.ext (hemiFwdA6_hemiInvA6 true hwA_ne).symm
  have hA_psi : m = psiS2xS2_A6 (fingerH_A6 (WithLp.toLp 2 ![4, q 0, q 1, 0])) := by
    rw [← hwA, hwA_eq, ← fingerHM_A6_psi]; rfl
  let x := fingerH_A6 (WithLp.toLp 2 ![4, q 0, q 1, 0])
  have hx_belt : x 1 = 1 ∧ x 2 = 0 := (psi_mem_belt_A6_iff x).mp (hA_psi ▸ ⟨wB, hwB0⟩)
  have hq1 : q 1 = 0 := by simpa [x, fingerH_A6_x2_coord] using hx_belt.2
  have hx3 : x 3 = 0 := rfl
  have hρ : fingerRho_A6 (q 1) 0 = 1 := fingerRho_A6_eq_one (by rw [hq1]; norm_num)
  have hα : plateau1D_A6 (-10) 10 W_H_A6 4 = 1 := plateau1D_A6_eq_one W_H_A6_pos (by norm_num) (by norm_num)
  have hx0_eq : x 0 = 4 - fingerPhi_A6 (q 0) := by
    change (fingerHA_A6 (WithLp.toLp 2 ![4, q 0, q 1, 0])) 0 = _
    simp only [fingerHA_A6, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hρ, hα, one_mul, one_mul]
  have hx1_eq : q 0 + plateau1D_A6 (-6) 6 W_H_A6 (q 0) * fingerG_A6 (x 0) = 1 := by
    have h1 := hx_belt.1
    dsimp only [x, fingerH_A6, fingerHB_A6] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hA0 : fingerHA_A6 (WithLp.toLp 2 ![4, q 0, q 1, 0]) 0 = x 0 := rfl
    rw [hA0] at h1
    change q 0 + fingerRho_A6 (q 1) 0 * plateau1D_A6 (-6) 6 W_H_A6 (q 0) * fingerG_A6 (x 0) = 1 at h1
    rwa [hρ, one_mul] at h1
  -- Rule out `q 0 > -5/2` and `q 0 < -9/2`!
  have hq0_hi : q 0 ≤ -5 / 2 := by
    by_contra hgt; push Not at hgt
    by_cases hge : -3 / 2 ≤ q 0
    · rw [fingerPhi_A6_eq_zero_of_ge hge, sub_zero] at hx0_eq
      rw [hx0_eq, fingerG_A6_eq_zero_of_sq_ge (by norm_num), mul_zero, add_zero] at hx1_eq
      apply hne; rw [hA_psi]; unfold p_A6; congr 1
      ext i; fin_cases i
      · exact hx0_eq
      · exact hx_belt.1
      · exact hx_belt.2
      · exact hx3
    · push Not at hge
      have hφ2 := fingerPhi_A6_le_two_of_ge hgt.le
      have hx0_ge : 2 ≤ |x 0| := le_trans (by linarith) (le_abs_self (x 0))
      have hg_np := fingerG_A6_nonpos_of_abs_ge hx0_ge
      have hμ_nn := (plateau1D_A6_bounds (-6) 6 W_H_A6 (q 0)).1
      have hmul_np := mul_nonpos_of_nonneg_of_nonpos hμ_nn hg_np
      linarith
  have hq0_lo : -9 / 2 ≤ q 0 := by
    by_contra hlt; push Not at hlt
    by_cases hfar : -(10 + W_H_A6) ≤ q 0
    · have hφ6 := fingerPhi_A6_ge_six_of_mid hfar hlt.le
      have hx0_le : x 0 ≤ -2 := by linarith
      have hx0_ge : 2 ≤ |x 0| := by rw [abs_of_nonpos (by linarith)]; linarith
      have hg_np := fingerG_A6_nonpos_of_abs_ge hx0_ge
      have hμ_nn := (plateau1D_A6_bounds (-6) 6 W_H_A6 (q 0)).1
      have hmul_np := mul_nonpos_of_nonneg_of_nonpos hμ_nn hg_np
      linarith
    · push Not at hfar
      have hμ0 : plateau1D_A6 (-6) 6 W_H_A6 (q 0) = 0 :=
        plateau1D_A6_eq_zero_of_le W_H_A6_pos (by linarith [W_H_A6_pos])
      rw [hμ0, zero_mul, add_zero] at hx1_eq
      linarith [W_H_A6_ge_ten]
  -- On `q 0 ∈ [-9/2, -5/2]`, `x 0 = 2(q 0 + 7/2) ∈ [-2, 2]` and `2 - 2 x 0 ^ 2 = 1`, so `x 0 ^ 2 = 1/2`!
  rw [fingerPhi_A6_mid hq0_lo hq0_hi] at hx0_eq
  have hx0_abs : |x 0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [plateau1D_A6_eq_one W_H_A6_pos (by linarith) (by linarith), one_mul,
    fingerG_A6_mid hx0_abs] at hx1_eq
  have hx0_sq : x 0 ^ 2 = 1 / 2 := by linarith
  refine ⟨x, ⟨⟨?_, ?_, ?_⟩, ?_⟩, hA_psi.symm⟩
  · rw [abs_le]; constructor <;> nlinarith
  · rw [hx_belt.1]; norm_num
  · rw [hx_belt.2, hx3]; norm_num
  · rw [hx0_sq, hx_belt.1]; norm_num

/-- Constant zero control map on compact `SphereS2 × SphereS2`. -/
def r_A6 : SphereS2 × SphereS2 → HalfLine := fun _ => 0

/-- Constant unit control radius. -/
def δ_det_A6 : ControlRadius := ControlRadius.const 1 (by norm_num)

lemma hasControlDiameter_r_A6 (ε : ControlRadius) (S : Set (SphereS2 × SphereS2)) :
    HasControlDiameter r_A6 ε S := fun _ _ _ _ => by
  change dist (0 : HalfLine) 0 < ε 0; rw [dist_self]; exact ε.pos 0

/-- **Singleton Smooth Outer Collar System on `S² × S²` (`collar_A6`)** (`χ = ι₁ = ι₂ = Unit`). -/
def collar_A6 : SmoothOuterCollarSystem r_A6 (step3CollarRadius δ_det_A6) Unit Unit Unit
    (fun _ => belt_A6) (fun _ => att_A6) (Equiv.refl Unit) (fun _ => p_A6)
    (fun _ => ()) (fun _ => ()) where
  φ := fun _ => psiS2xS2_A6
  φ_sm := fun _ => psiS2xS2_A6_contMDiff.contMDiffOn
  φ_open := fun _ => psiS2xS2_A6_isOpenEmbedding.comp isOpen_whitneyModelOuterThickOpen.isOpenEmbedding_subtypeVal
  φ_bij := fun _ x _ => psiS2xS2_A6_bijective_fderiv x
  φ_pw := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
  φ_lf := locallyFinite_of_finite _
  φ_small := fun _ => hasControlDiameter_r_A6 _ _
  φ_disj_p := fun _ => by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨_, hp⟩
    have hx4 : x = WithLp.toLp 2 ![4, 1, 0, 0] := psiS2xS2_A6_injective hp.symm
    have h0 := hx.1.1; rw [hx4] at h0
    change |(4 : ℝ)| ≤ 3 / 2 at h0; norm_num at h0
  φ_A_thick := fun _ => by
    ext m; constructor
    · rintro ⟨hmA, x, hx, rfl⟩
      have hb := whitneyModelOuterThickOpen_sharp_bounds_A6 hx
      exact ⟨x, ⟨hx, (psi_mem_att_A6_in_box_iff hb.1 hb.2.1 (by linarith [hb.2.2])).mp hmA⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hEq⟩, rfl⟩
      have hb := whitneyModelOuterThickOpen_sharp_bounds_A6 hx
      exact ⟨(psi_mem_att_A6_in_box_iff hb.1 hb.2.1 (by linarith [hb.2.2])).mpr hEq, x, hx, rfl⟩
  φ_B_thick := fun _ => by
    ext m; constructor
    · rintro ⟨hmB, x, hx, rfl⟩
      exact ⟨x, ⟨hx, (psi_mem_belt_A6_iff x).mp hmB⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hEq⟩, rfl⟩
      exact ⟨(psi_mem_belt_A6_iff x).mpr hEq, x, hx, rfl⟩
  φ_otherA_thick := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
  φ_otherB_thick := fun _ _ hne => (hne (Subsingleton.elim _ _)).elim
  excess_cover := fun x y m hm hnot => by
    have hne : m ≠ p_A6 := fun hEq => hnot ⟨Subsingleton.elim _ _, hEq⟩
    exact ⟨(), Subsingleton.elim _ _, Subsingleton.elim _ _, att_inter_belt_A6 hm hne⟩

/-! ## Section 5 — Dual System Pair `(S_sys_A6, S_big_A6)` via `exists_annularSphereCollarDualSystem_pair_of_geometricDuals` -/

private lemma closure_collar_subset_psi_A6 :
    closure (psiS2xS2_A6 '' whitneyModelOuterThickOpen) ⊆ Set.range psiS2xS2_A6 := by
  let B : Set Euc4 := {x : Euc4 | |x 0| ≤ 2 ∧ |x 1| ≤ 4 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 2}
  have hB_cpt : IsCompact B := by
    have hcl : IsClosed B :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
          (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.pow 2).add
            ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.pow 2)) continuous_const))
    have hbd : Bornology.IsBounded B := Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 10) |>.subset fun x hx => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖x‖ ^ 2 ≤ 100 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : x 0 ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [hx.1, abs_nonneg (x 0)]
        have h1 : x 1 ^ 2 ≤ 16 := by rw [← sq_abs]; nlinarith [hx.2.1, abs_nonneg (x 1)]
        linarith [hx.2.2]
      nlinarith [norm_nonneg x]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hsub : psiS2xS2_A6 '' whitneyModelOuterThickOpen ⊆ psiS2xS2_A6 '' B :=
    Set.image_mono fun x hx => by
      have hb := whitneyModelOuterThickOpen_sharp_bounds_A6 hx
      exact ⟨hb.1.le, hb.2.1.le, hb.2.2.le⟩
  exact (closure_minimal hsub (hB_cpt.image psiS2xS2_A6_contMDiff.continuous).isClosed).trans
    (Set.image_subset_range _ _)

private lemma exists_dualSystem_pair_A6 :
    ∃ (S_sys : AnnularSphereCollarDualSystem r_A6 δ_det_A6 (Unit ⊕ Unit) Unit)
      (S_big : AnnularSphereCollarDualSystem r_A6 (step3CollarRadius δ_det_A6) (Unit ⊕ Unit) Unit),
      S_sys.sph = SmoothOuterCollarSystem.sph (fun _ : Unit => belt_A6) (fun _ : Unit => att_A6) ∧
      (∀ l : Unit, S_sys.colCore l = collar_A6.φ l '' whitneyModelOuterCollar) ∧
      S_big.sph = SmoothOuterCollarSystem.sph (fun _ : Unit => belt_A6) (fun _ : Unit => att_A6) ∧
      (∀ l : Unit, S_big.colCore l = collar_A6.φ l '' whitneyModelBigCollar) := by
  let p1 : SphereS2 := ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![1, 0]), sphereS2HemispherePlus_mem_sphere _⟩
  let p4 : SphereS2 := ⟨sphereS2HemispherePlus (WithLp.toLp 2 ![4, 0]), sphereS2HemispherePlus_mem_sphere _⟩
  have hp1_ne : p1 ≠ southPoleS2_A7 := hemiFwdA6_ne_pole true _
  have hp4_ne : p4 ≠ southPoleS2_A7 := hemiFwdA6_ne_pole true _
  have hatt_S : att_A6.core southPoleS2_A7 = (p4, southPoleS2_A7) := by
    rw [att_A6_core, att0_A6_core]
    exact fingerHM_A6_eq_self_of_not_mem fun ⟨z, _, hz⟩ =>
      ((psiS2xS2_A6_mem_range_iff _).mp ⟨z, hz⟩).2 rfl
  let dual : Unit ⊕ Unit → AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅ :=
    Sum.elim (fun _ => dualBelt_A7) (fun _ => dualAtt_A7)
  let s_dual : Unit ⊕ Unit → SphereS2 := fun _ => southPoleS2_A7
  let pole : Unit ⊕ Unit → SphereS2 := Sum.elim (fun _ => p1) (fun _ => p4)
  refine exists_annularSphereCollarDualSystem_pair_of_geometricDuals continuous_const δ_det_A6 collar_A6
    (fun _ => hasControlDiameter_r_A6 _ _) ?_ ?_ (fun _ => hasControlDiameter_r_A6 _ _)
    (locallyFinite_of_finite _) ?_ dual (fun _ => hasControlDiameter_r_A6 _ _)
    s_dual pole ?_ ?_ ?_ ?_
  · rintro (u | u)
    · exact belt_A6_core_inj
    · exact att_A6_core_inj
  · rintro (u | u) s v
    · exact mkShiftedFactorSphere_A6_bijective_fderiv false _ s v
    · exact att_A6_bijective_fderiv s v
  · intro i j hij
    -- `Set.range belt_A6.core ∩ Set.range att_A6.core` has at most 3 points (`p_A6` and `Ψ(±√(1/2), 1, 0, 0)`)!
    have hfin_ba : (Set.range belt_A6.core ∩ Set.range att_A6.core).Finite := by
      let S3 : Set (SphereS2 × SphereS2) :=
        {p_A6, psiS2xS2_A6 (WithLp.toLp 2 ![Real.sqrt (1 / 2), 1, 0, 0]),
          psiS2xS2_A6 (WithLp.toLp 2 ![-Real.sqrt (1 / 2), 1, 0, 0])}
      have hS3 : S3.Finite := ((Set.finite_singleton _).insert _).insert _
      refine hS3.subset ?_
      intro m hm
      by_cases hp : m = p_A6
      · exact Or.inl hp
      · rcases att_inter_belt_A6 ⟨hm.2, hm.1⟩ hp with ⟨x, hxCol, rfl⟩
        have hb := whitneyModelOuterThickOpen_sharp_bounds_A6 (whitneyModelOuterCollar_subset_outerThickOpen' hxCol)
        have hB := (psi_mem_belt_A6_iff x).mp hm.1
        have hA := (psi_mem_att_A6_in_box_iff hb.1 hb.2.1 (by linarith [hb.2.2])).mp hm.2
        have hsq : x 0 ^ 2 = 1 / 2 := by linarith [hB.1, hA.1]
        have hsqrt : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
        have hor : x 0 = Real.sqrt (1 / 2) ∨ x 0 = -Real.sqrt (1 / 2) :=
          sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hsqrt.symm)
        rcases hor with hpos | hneg
        · right; left; congr 1; ext k; fin_cases k <;> simp [hpos, hB.1, hB.2, hA.2]
        · right; right; congr 1; ext k; fin_cases k <;> simp [hneg, hB.1, hB.2, hA.2]
    cases i with
    | inl u => cases j with
      | inl v => exact (hij (by cases u; cases v; rfl)).elim
      | inr v => exact hfin_ba
    | inr u => cases j with
      | inl v => rw [Set.inter_comm]; exact hfin_ba
      | inr v => exact (hij (by cases u; cases v; rfl)).elim
  · rintro (u | u)
    · exact (belt_A6_core southPoleS2_A7).trans (dualBelt_A7_core p1).symm
    · exact hatt_S.trans (dualAtt_A7_core p4).symm
  · rintro (u | u) hmem
    · rcases hmem with hS | hC
      · rcases mem_iUnion₂.mp hS with ⟨j, hne, ⟨w, hw⟩⟩
        cases j with
        | inl v => exact hne (by cases u; cases v; rfl)
        | inr v =>
          change att_A6.core w = belt_A6.core southPoleS2_A7 at hw
          rw [belt_A6_core, att_A6_core, att0_A6_core] at hw
          have hnot : (p4, w) ∉ psiS2xS2_A6 '' fingerBox_A6 → False := fun hnm => by
            rw [fingerHM_A6_eq_self_of_not_mem hnm] at hw
            exact hp4_ne (congrArg Prod.fst hw)
          by_cases hnm : (p4, w) ∈ psiS2xS2_A6 '' fingerBox_A6
          · rcases hnm with ⟨z, _, hz⟩
            rw [← hz, fingerHM_A6_psi] at hw
            exact ((psiS2xS2_A6_mem_range_iff _).mp ⟨fingerH_A6 z, hw⟩).1 rfl
          · exact hnot hnm
      · rcases mem_iUnion.mp hC with ⟨_, hcl⟩
        have hmemR : belt_A6.core southPoleS2_A7 ∈ Set.range psiS2xS2_A6 := closure_collar_subset_psi_A6 hcl
        rw [belt_A6_core] at hmemR
        exact ((psiS2xS2_A6_mem_range_iff _).mp hmemR).1 rfl
    · rcases hmem with hS | hC
      · rcases mem_iUnion₂.mp hS with ⟨j, hne, ⟨w, hw⟩⟩
        cases j with
        | inl v =>
          change belt_A6.core w = att_A6.core southPoleS2_A7 at hw
          rw [belt_A6_core, hatt_S] at hw
          exact hp1_ne (congrArg Prod.snd hw)
        | inr v => exact hne (by cases u; cases v; rfl)
      · rcases mem_iUnion.mp hC with ⟨_, hcl⟩
        have hmemR : att_A6.core southPoleS2_A7 ∈ Set.range psiS2xS2_A6 := closure_collar_subset_psi_A6 hcl
        rw [hatt_S] at hmemR
        exact ((psiS2xS2_A6_mem_range_iff _).mp hmemR).2 rfl
  · rintro (u | u) x hx
    · rcases hx with hS | hC
      · rcases mem_iUnion.mp hS with ⟨j, ⟨w, hw⟩⟩
        cases j with
        | inl v =>
          change belt_A6.core w = dualBelt_A7.core x at hw
          rw [belt_A6_core, dualBelt_A7_core] at hw
          exact (congrArg Prod.snd hw).symm
        | inr v =>
          change att_A6.core w = dualBelt_A7.core x at hw
          rw [dualBelt_A7_core, att_A6_core, att0_A6_core] at hw
          by_cases hnm : (p4, w) ∈ psiS2xS2_A6 '' fingerBox_A6
          · rcases hnm with ⟨z, _, hz⟩
            rw [← hz, fingerHM_A6_psi] at hw
            exact False.elim (((psiS2xS2_A6_mem_range_iff _).mp ⟨fingerH_A6 z, hw⟩).1 rfl)
          · rw [fingerHM_A6_eq_self_of_not_mem hnm] at hw
            exact False.elim (hp4_ne (congrArg Prod.fst hw))
      · rcases mem_iUnion.mp hC with ⟨_, ⟨z, _, hz⟩⟩
        change psiS2xS2_A6 z = dualBelt_A7.core x at hz
        rw [dualBelt_A7_core] at hz
        exact False.elim (((psiS2xS2_A6_mem_range_iff _).mp ⟨z, hz⟩).1 rfl)
    · rcases hx with hS | hC
      · rcases mem_iUnion.mp hS with ⟨j, ⟨w, hw⟩⟩
        cases j with
        | inl v =>
          change belt_A6.core w = dualAtt_A7.core x at hw
          rw [belt_A6_core, dualAtt_A7_core] at hw
          exact False.elim (hp1_ne (congrArg Prod.snd hw))
        | inr v =>
          change att_A6.core w = dualAtt_A7.core x at hw
          rw [dualAtt_A7_core, att_A6_core, att0_A6_core] at hw
          by_cases hnm : (p4, w) ∈ psiS2xS2_A6 '' fingerBox_A6
          · rcases hnm with ⟨z, _, hz⟩
            rw [← hz, fingerHM_A6_psi] at hw
            exact False.elim (((psiS2xS2_A6_mem_range_iff _).mp ⟨fingerH_A6 z, hw⟩).2 rfl)
          · rw [fingerHM_A6_eq_self_of_not_mem hnm] at hw
            exact (congrArg Prod.fst hw).symm
      · rcases mem_iUnion.mp hC with ⟨_, ⟨z, _, hz⟩⟩
        change psiS2xS2_A6 z = dualAtt_A7.core x at hz
        rw [dualAtt_A7_core] at hz
        exact False.elim (((psiS2xS2_A6_mem_range_iff _).mp ⟨z, hz⟩).2 rfl)
  · -- Transversality at `(S, p1)` and `(p4, S)` via `isManifoldTransverseAt_iff_chart` in `s2xS2OrientChart_A6`!
    have hrefl_cd : ∀ s₀ : SphereS2, ContDiff ℝ ∞ (fun t : Euc 2 => sphereReflectTo s₀ (sphereS2HemispherePlus t)) := fun s₀ => by
      have hr : ContDiff ℝ ∞ (sphereReflectTo s₀) := by
        unfold sphereReflectTo; split_ifs
        · exact contDiff_id
        · exact contDiff_id.sub (((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).div_const _).smul contDiff_const)
      exact hr.comp contDiff_sphereS2HemispherePlus
    have hrefl_0 : ∀ s₀ : SphereS2, sphereReflectTo s₀ (sphereS2HemispherePlus 0) = s₀.1 := fun s₀ => by
      have h0 : sphereS2HemispherePlus 0 = Core.northPoleS2.1 := by
        ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, Core.northPoleS2]
      rw [h0, sphereReflectTo_northPole]
    have hrefl_0_sub : ∀ s₀ : SphereS2,
        (⟨sphereReflectTo s₀ (sphereS2HemispherePlus 0),
          sphereReflectTo_mem_sphere s₀ (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) = s₀ :=
      fun s₀ => Subtype.ext (hrefl_0 s₀)
    have hrefl_bij : ∀ (isPlus : Bool) (s₀ : SphereS2) (hs : s₀ ≠ hemiPoleA6 isPlus),
        Function.Bijective (fderiv ℝ (fun t : Euc 2 => hemiInvA6 isPlus (sphereReflectTo s₀ (sphereS2HemispherePlus t))) 0) := by
      intro isPlus s₀ hs
      let f : Euc 2 → Euc 2 := fun t => hemiInvA6 isPlus (sphereReflectTo s₀ (sphereS2HemispherePlus t))
      let g : Euc 2 → Euc 2 := fun u => hemiInvA6 true (sphereReflectTo s₀ (hemiFwdA6 isPlus u))
      have hf0 : f 0 = hemiInvA6 isPlus s₀.1 := by dsimp only [f]; rw [hrefl_0]
      have hf_diff : DifferentiableAt ℝ f 0 :=
        ((contDiffAt_hemiInvA6 isPlus (by rw [hrefl_0]; exact (hemiDenom_pos_A6 isPlus hs).ne')).comp 0
          (hrefl_cd s₀).contDiffAt).differentiableAt (by simp)
      have hg_diff : DifferentiableAt ℝ g (f 0) := by
        rw [hf0]
        have hself : sphereReflectTo s₀ s₀.1 = Core.northPoleS2.1 := by
          rw [← sphereReflectTo_northPole s₀, sphereReflectTo_involutive]
        have hval : sphereReflectTo s₀ (hemiFwdA6 isPlus (hemiInvA6 isPlus s₀.1)) = Core.northPoleS2.1 := by
          rw [hemiFwdA6_hemiInvA6 isPlus hs]; exact hself
        have hr_cd : ContDiff ℝ ∞ (sphereReflectTo s₀) := by
          unfold sphereReflectTo; split_ifs
          · exact contDiff_id
          · exact contDiff_id.sub (((contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)).div_const _).smul contDiff_const)
        have hpos : (1 : ℝ) + Core.northPoleS2.1 2 ≠ 0 := by
          change (1 : ℝ) + 1 ≠ 0; norm_num
        exact ((contDiffAt_hemiInvA6 true (by
            dsimp only [Function.comp_apply, ↓reduceIte]; rw [hval]; exact hpos)).comp _
          (hr_cd.contDiffAt.comp _ (contDiff_hemiFwdA6 isPlus).contDiffAt)).differentiableAt (by simp)
      have hev : (g ∘ f) =ᶠ[𝓝 (0 : Euc 2)] id := by
        have hopen : ∀ᶠ t in 𝓝 (0 : Euc 2),
            (⟨sphereReflectTo s₀ (sphereS2HemispherePlus t),
              sphereReflectTo_mem_sphere s₀ (sphereS2HemispherePlus_mem_sphere t)⟩ : SphereS2) ≠ hemiPoleA6 isPlus :=
          (Continuous.subtype_mk (hrefl_cd s₀).continuous _).continuousAt.eventually
            (isOpen_ne.mem_nhds (by
              change (⟨sphereReflectTo s₀ (sphereS2HemispherePlus 0),
                sphereReflectTo_mem_sphere s₀ (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) ≠ hemiPoleA6 isPlus
              rw [hrefl_0_sub]; exact hs))
        filter_upwards [hopen] with t ht
        change hemiInvA6 true (sphereReflectTo s₀ (hemiFwdA6 isPlus (hemiInvA6 isPlus (sphereReflectTo s₀ (sphereS2HemispherePlus t))))) = t
        rw [hemiFwdA6_hemiInvA6 isPlus ht, sphereReflectTo_involutive]
        exact hemiInvA6_hemiFwdA6 true t
      have hcomp : (fderiv ℝ g (f 0)).comp (fderiv ℝ f 0) = ContinuousLinearMap.id ℝ (Euc 2) := by
        rw [← (hg_diff.hasFDerivAt.comp 0 hf_diff.hasFDerivAt).fderiv, hev.fderiv_eq, fderiv_id]
      have hinj : Function.Injective (fderiv ℝ f 0) := fun a b hab => by
        have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hcomp
        have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hcomp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [← ha, ← hb, hab]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rintro (u | u)
    · -- `belt_A6` vs `dualBelt_A7` at `(southPoleS2_A7, p1)` in chart `e_FT = s2xS2OrientChart_A6 false true`!
      let eFT := s2xS2OrientChart_A6 false true
      have heFT := s2xS2OrientChart_A6_mem_maximalAtlas false true
      let g₁ : Euc 2 → SphereS2 × SphereS2 := fun t => belt_A6.extMap (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t), 0)
      let g₂ : Euc 2 → SphereS2 × SphereS2 := fun t => dualBelt_A7.extMap (sphereReflectTo p1 (sphereS2HemispherePlus t), 0)
      have hg₁_eq : ∀ t, g₁ t = (⟨sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩, p1) := fun t =>
        (belt_A6.extMap_eq ⟨_, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
          ⟨0, mem_closedBall_self zero_le_one⟩).trans (belt_A6_core _)
      have hg₂_eq : ∀ t, g₂ t = (southPoleS2_A7, ⟨sphereReflectTo p1 (sphereS2HemispherePlus t),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩) := fun t =>
        (dualBelt_A7.extMap_eq ⟨_, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
          ⟨0, mem_closedBall_self zero_le_one⟩).trans (dualBelt_A7_core _)
      have hg₁_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₁ :=
        belt_A6.contMDiffOn_extMap.comp_contMDiff ((hrefl_cd _).prodMk contDiff_const).contMDiff fun t =>
          mem_annularSphereDomain_of_sphere ⟨_, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere t)⟩ 0
      have hg₂_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₂ :=
        dualBelt_A7.contMDiffOn_extMap.comp_contMDiff ((hrefl_cd _).prodMk contDiff_const).contMDiff fun t =>
          mem_annularSphereDomain_of_sphere ⟨_, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere t)⟩ 0
      have hsrc1 : g₁ 0 ∈ eFT.source := by
        rw [hg₁_eq]; exact ⟨by rw [hrefl_0_sub]; exact southPoleS2_A7_ne_north, hp1_ne⟩
      have hsrc2 : g₂ 0 ∈ eFT.source := by
        rw [hg₂_eq]; exact ⟨southPoleS2_A7_ne_north, by rw [hrefl_0_sub]; exact hp1_ne⟩
      refine (isManifoldTransverseAt_iff_chart hg₁_sm.contMDiffAt hg₂_sm.contMDiffAt heFT hsrc1 hsrc2).mpr ?_
      intro _
      let f₁ : Euc 2 → Euc 2 := fun t => hemiInvA6 false (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t))
      let f₂ : Euc 2 → Euc 2 := fun t => hemiInvA6 true (sphereReflectTo p1 (sphereS2HemispherePlus t))
      have he1 : (eFT ∘ g₁) = fun t => euc2ProdCLE_A6 (f₁ t, hemiInvA6 true p1.1) := funext fun t => by
        change eFT (g₁ t) = _; rw [hg₁_eq]; rfl
      have he2 : (eFT ∘ g₂) = fun t => euc2ProdCLE_A6 (hemiInvA6 false southPoleS2_A7.1, f₂ t) := funext fun t => by
        change eFT (g₂ t) = _; rw [hg₂_eq]; rfl
      have hf1_d : DifferentiableAt ℝ f₁ 0 :=
        ((contDiffAt_hemiInvA6 false (by rw [hrefl_0]; exact (hemiDenom_pos_A6 false southPoleS2_A7_ne_north).ne')).comp 0
          (hrefl_cd _).contDiffAt).differentiableAt (by simp)
      have hf2_d : DifferentiableAt ℝ f₂ 0 :=
        ((contDiffAt_hemiInvA6 true (by rw [hrefl_0]; exact (hemiDenom_pos_A6 true hp1_ne).ne')).comp 0
          (hrefl_cd _).contDiffAt).differentiableAt (by simp)
      have hfd1 : HasFDerivAt (eFT ∘ g₁)
          (euc2ProdCLE_A6.toContinuousLinearMap.comp ((fderiv ℝ f₁ 0).prod (0 : Euc 2 →L[ℝ] Euc 2))) 0 := by
        rw [he1]; exact euc2ProdCLE_A6.hasFDerivAt.comp 0 (hf1_d.hasFDerivAt.prodMk (hasFDerivAt_const _ 0))
      have hfd2 : HasFDerivAt (eFT ∘ g₂)
          (euc2ProdCLE_A6.toContinuousLinearMap.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (fderiv ℝ f₂ 0))) 0 := by
        rw [he2]; exact euc2ProdCLE_A6.hasFDerivAt.comp 0 ((hasFDerivAt_const _ 0).prodMk hf2_d.hasFDerivAt)
      rw [hfd1.fderiv, hfd2.fderiv, eq_top_iff]
      intro z _
      obtain ⟨a, ha⟩ := (hrefl_bij false southPoleS2_A7 southPoleS2_A7_ne_north).2 (euc4ToEuc2Prod z).1
      obtain ⟨b, hb⟩ := (hrefl_bij true p1 hp1_ne).2 (euc4ToEuc2Prod z).2
      have hsum : euc2ProdCLE_A6 (fderiv ℝ f₁ 0 a, 0) + euc2ProdCLE_A6 (0, fderiv ℝ f₂ 0 b) = z := by
        rw [← euc2ProdCLE_A6.map_add]; change euc2ProdToEuc4 (fderiv ℝ f₁ 0 a + 0, 0 + fderiv ℝ f₂ 0 b) = z
        rw [add_zero, zero_add, ha, hb, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [← hsum]; exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩
    · -- `att_A6` vs `dualAtt_A7` at `(p4, southPoleS2_A7)` in chart `e_TF = s2xS2OrientChart_A6 true false`!
      let eTF := s2xS2OrientChart_A6 true false
      have heTF := s2xS2OrientChart_A6_mem_maximalAtlas true false
      let g₁ : Euc 2 → SphereS2 × SphereS2 := fun t => att_A6.extMap (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t), 0)
      let g₂ : Euc 2 → SphereS2 × SphereS2 := fun t => dualAtt_A7.extMap (sphereReflectTo p4 (sphereS2HemispherePlus t), 0)
      have hg₁_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₁ :=
        att_A6.contMDiffOn_extMap.comp_contMDiff ((hrefl_cd _).prodMk contDiff_const).contMDiff fun t =>
          mem_annularSphereDomain_of_sphere ⟨_, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere t)⟩ 0
      have hg₂_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₂ :=
        dualAtt_A7.contMDiffOn_extMap.comp_contMDiff ((hrefl_cd _).prodMk contDiff_const).contMDiff fun t =>
          mem_annularSphereDomain_of_sphere ⟨_, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere t)⟩ 0
      have hg₁_0 : g₁ 0 = (p4, southPoleS2_A7) := by
        have h := att_A6.extMap_eq
          ⟨sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus 0),
            sphereReflectTo_mem_sphere southPoleS2_A7 (sphereS2HemispherePlus_mem_sphere 0)⟩
          ⟨0, mem_closedBall_self zero_le_one⟩
        have hsub : (⟨sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus 0),
          sphereReflectTo_mem_sphere southPoleS2_A7 (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) = southPoleS2_A7 :=
          hrefl_0_sub southPoleS2_A7
        change att_A6.extMap (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus 0), 0) = _
        rw [h, hsub]; exact hatt_S
      have hg₂_eq : ∀ t, g₂ t = (⟨sphereReflectTo p4 (sphereS2HemispherePlus t),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩, southPoleS2_A7) := fun t =>
        (dualAtt_A7.extMap_eq ⟨_, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
          ⟨0, mem_closedBall_self zero_le_one⟩).trans (dualAtt_A7_core _)
      have hsrc1 : g₁ 0 ∈ eTF.source := by rw [hg₁_0]; exact ⟨hp4_ne, southPoleS2_A7_ne_north⟩
      have hsrc2 : g₂ 0 ∈ eTF.source := by
        rw [hg₂_eq]; exact ⟨by rw [hrefl_0_sub]; exact hp4_ne, southPoleS2_A7_ne_north⟩
      refine (isManifoldTransverseAt_iff_chart hg₁_sm.contMDiffAt hg₂_sm.contMDiffAt heTF hsrc1 hsrc2).mpr ?_
      intro _
      let f₁ : Euc 2 → Euc 2 := fun t => hemiInvA6 false (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t))
      let f₂ : Euc 2 → Euc 2 := fun t => hemiInvA6 true (sphereReflectTo p4 (sphereS2HemispherePlus t))
      -- Near `t = 0`, `att0_A6.core (...)` stays outside the compact box `psiS2xS2_A6 '' fingerBox_A6`, so `fingerHM_A6 = id`!
      have he1_ev : (eTF ∘ g₁) =ᶠ[𝓝 (0 : Euc 2)] fun t => euc2ProdCLE_A6 (hemiInvA6 true p4.1, f₁ t) := by
        have hcl : IsClosed (psiS2xS2_A6 '' fingerBox_A6) :=
          (isCompact_fingerBox_A6.image psiS2xS2_A6_contMDiff.continuous).isClosed
        have hnot : (p4, southPoleS2_A7) ∉ psiS2xS2_A6 '' fingerBox_A6 := by
          rintro ⟨z, _, hz⟩; exact ((psiS2xS2_A6_mem_range_iff _).mp ⟨z, hz⟩).2 rfl
        have hcont0 : Continuous (fun t : Euc 2 => (p4, (⟨sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t),
            sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere t)⟩ : SphereS2))) :=
          continuous_const.prodMk (Continuous.subtype_mk (hrefl_cd _).continuous _)
        filter_upwards [hcont0.continuousAt.preimage_mem_nhds
          (hcl.isOpen_compl.mem_nhds (by
            change (p4, (⟨sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus 0),
              sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2)) ∉ _
            rw [hrefl_0_sub]; exact hnot))] with t ht
        have h0 := att_A6.extMap_eq
          ⟨sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t),
            sphereReflectTo_mem_sphere southPoleS2_A7 (sphereS2HemispherePlus_mem_sphere t)⟩
          ⟨0, mem_closedBall_self zero_le_one⟩
        change eTF (att_A6.extMap (sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t), 0)) = _
        rw [h0]
        change eTF (att_A6.core ⟨sphereReflectTo southPoleS2_A7 (sphereS2HemispherePlus t), _⟩) = _
        rw [att_A6_core, att0_A6_core, fingerHM_A6_eq_self_of_not_mem ht]; rfl
      have he2 : (eTF ∘ g₂) = fun t => euc2ProdCLE_A6 (f₂ t, hemiInvA6 false southPoleS2_A7.1) := funext fun t => by
        change eTF (g₂ t) = _; rw [hg₂_eq]; rfl
      have hf1_d : DifferentiableAt ℝ f₁ 0 :=
        ((contDiffAt_hemiInvA6 false (by rw [hrefl_0]; exact (hemiDenom_pos_A6 false southPoleS2_A7_ne_north).ne')).comp 0
          (hrefl_cd _).contDiffAt).differentiableAt (by simp)
      have hf2_d : DifferentiableAt ℝ f₂ 0 :=
        ((contDiffAt_hemiInvA6 true (by rw [hrefl_0]; exact (hemiDenom_pos_A6 true hp4_ne).ne')).comp 0
          (hrefl_cd _).contDiffAt).differentiableAt (by simp)
      have hfd1 : fderiv ℝ (eTF ∘ g₁) 0 =
          euc2ProdCLE_A6.toContinuousLinearMap.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (fderiv ℝ f₁ 0)) := by
        rw [he1_ev.fderiv_eq]
        exact (euc2ProdCLE_A6.hasFDerivAt.comp 0 ((hasFDerivAt_const _ 0).prodMk hf1_d.hasFDerivAt)).fderiv
      have hfd2 : HasFDerivAt (eTF ∘ g₂)
          (euc2ProdCLE_A6.toContinuousLinearMap.comp ((fderiv ℝ f₂ 0).prod (0 : Euc 2 →L[ℝ] Euc 2))) 0 := by
        rw [he2]; exact euc2ProdCLE_A6.hasFDerivAt.comp 0 (hf2_d.hasFDerivAt.prodMk (hasFDerivAt_const _ 0))
      rw [hfd1, hfd2.fderiv, eq_top_iff]
      intro z _
      obtain ⟨b, hb⟩ := (hrefl_bij true p4 hp4_ne).2 (euc4ToEuc2Prod z).1
      obtain ⟨a, ha⟩ := (hrefl_bij false southPoleS2_A7 southPoleS2_A7_ne_north).2 (euc4ToEuc2Prod z).2
      have hsum : euc2ProdCLE_A6 (0, fderiv ℝ f₁ 0 a) + euc2ProdCLE_A6 (fderiv ℝ f₂ 0 b, 0) = z := by
        rw [← euc2ProdCLE_A6.map_add]; change euc2ProdToEuc4 (0 + fderiv ℝ f₂ 0 b, fderiv ℝ f₁ 0 a + 0) = z
        rw [zero_add, add_zero, ha, hb, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [← hsum]; exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b, rfl⟩

/-- Expanded-collar dual system `S_big_A6` matched to `collar_A6`. -/
def S_big_A6 : AnnularSphereCollarDualSystem r_A6 (step3CollarRadius δ_det_A6) (Unit ⊕ Unit) Unit :=
  exists_dualSystem_pair_A6.choose_spec.choose

lemma S_big_A6_sph :
    S_big_A6.sph = SmoothOuterCollarSystem.sph (fun _ : Unit => belt_A6) (fun _ : Unit => att_A6) :=
  exists_dualSystem_pair_A6.choose_spec.choose_spec.2.2.1

lemma S_big_A6_colCore (l : Unit) :
    S_big_A6.colCore l = collar_A6.φ l '' whitneyModelBigCollar :=
  exists_dualSystem_pair_A6.choose_spec.choose_spec.2.2.2 l

end S2xS2CollarModelA6

#print axioms orientS2xS2_A6
#print axioms collar_A6
#print axioms S_big_A6

end Poincare4DModern.Outer
