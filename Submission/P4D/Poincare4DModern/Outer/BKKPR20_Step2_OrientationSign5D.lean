import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FramedNeckSlidePart2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# The geometric sign generator for Step 2

Changing the sign of a handle generator is a reparametrization of its attaching sphere
and of its actual handle chart. It does not move any of the handle or collar sets.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section

variable {W_hi M_mid M₁ ι κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  [DecidableEq κ]

/-- Realize one sign generator on the actual upper-half handle structure. The same positive
tube scales suffice. All intersections remain finite and transverse, and precisely the
selected attaching sphere's column changes sign. -/
theorem exists_sign_change_upperHalf_5d
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (a : κ)
    (orient : SmoothOrientation4D M_mid)
    (belt : ι → AnnularCInfFramedSphere M_mid ∅)
    (att : κ → AnnularCInfFramedSphere M_mid ∅)
    (cT : κ → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hTube : ∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube j (θ, w) = (att j).framing (θ, ⟨cT j • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
        nlinarith only [hw, hcT_pos j, hcT_le j]⟩))
    (hatt_inj : ∀ j, Function.Injective (att j).framing)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htr : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt i) q.1)
        (annularLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    ∃ (H' : RegularUpper3Half5D W_hi M_mid M₁ κ)
      (att' : κ → AnnularCInfFramedSphere M_mid ∅),
      H'.hi.botEmb = H.hi.botEmb ∧
      H'.hi_r₀ = H.hi_r₀ ∧
      H'.hi.H3 = H.hi.H3 ∧
      (∀ j (q : ModelH3), ∃ q₀ : ModelH3,
        ((H'.hi.h3Chart j).symm q).1 = ((H.hi.h3Chart j).symm q₀).1) ∧
      (∀ (m : M₁) (s : unitInterval),
        (H'.hi.collarHiHomeo.symm (m, s)).1 = (H.hi.collarHiHomeo.symm (m, s)).1) ∧
      (∀ j, att' j = if j = a then (att j).reverseOrientStep2 else att j) ∧
      (∀ j, Function.Injective (att' j).framing) ∧
      (∀ j, (att' j).IsRegular) ∧
      (∀ j, Set.range (H'.hiTube j) = Set.range (H.hiTube j)) ∧
      (∀ j, j ≠ a → H'.hiTube j = H.hiTube j) ∧
      (∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube j (θ, w) = (att' j).framing (θ, ⟨cT j • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
          have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
          nlinarith only [hw, hcT_pos j, hcT_le j]⟩)) ∧
      ∃ hfin' : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att' j).core q.2}.Finite,
        (∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att' j).core q.2 →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt i) q.1)
            (annularLocalCoreMap4D (att' j) q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ i j, annularSphereAlgInter orient (belt i) (att' j) (hfin' i j) =
          if j = a then -(annularSphereAlgInter orient (belt i) (att j) (hfin i j))
          else annularSphereAlgInter orient (belt i) (att j) (hfin i j)) := by
  let φ : κ → (unitSphere 3 ≃ₜ unitSphere 3) :=
    fun j => if j = a then reflectX0SphereS2 else Homeomorph.refl _
  let H' := reparamUpperHalf_5d H φ
  let att' : κ → AnnularCInfFramedSphere M_mid ∅ :=
    fun j => if j = a then (att j).reverseOrientStep2 else att j
  have hAtt (j : κ) : att' j = if j = a then (att j).reverseOrientStep2 else att j := rfl
  have hInj : ∀ j, Function.Injective (att' j).framing := by
    intro j
    rw [hAtt j]
    split_ifs
    · exact AnnularCInfFramedSphere.reverseOrient_framing_injStep2 (hatt_inj j)
    · exact hatt_inj j
  have hReg : ∀ j, (att' j).IsRegular := by
    intro j
    rw [hAtt j]
    split_ifs
    · exact AnnularCInfFramedSphere.reverseOrient_isRegularStep2 (hatt_reg j)
    · exact hatt_reg j
  have hRange (j : κ) : Set.range (H'.hiTube j) = Set.range (H.hiTube j) := by
    ext m
    constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      exact ⟨(φ j θ, v), rfl⟩
    · rintro ⟨⟨θ, v⟩, rfl⟩
      refine ⟨((φ j).symm θ, v), ?_⟩
      change H.hiTube j (φ j ((φ j).symm θ), v) = H.hiTube j (θ, v)
      rw [(φ j).apply_symm_apply]
  have hInactive (j : κ) (hj : j ≠ a) : H'.hiTube j = H.hiTube j := by
    funext p
    change H.hiTube j (φ j p.1, p.2) = H.hiTube j p
    have hφ : φ j = Homeomorph.refl _ := if_neg hj
    rw [hφ] <;> rfl
  have hTube' : ∀ (j : κ) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H'.hiTube j (θ, w) = (att' j).framing (θ, ⟨cT j • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
        nlinarith only [hw, hcT_pos j, hcT_le j]⟩) := by
    intro j θ w
    have ht := reparamUpperHalf_5d_hiTube H φ j (θ, w)
    refine ht.trans ?_
    by_cases hj : j = a
    · have hφ : φ j = reflectX0SphereS2 := if_pos hj
      rw [hφ, hAtt j, if_pos hj]
      exact hTube j (reflectX0SphereS2 θ) w
    · have hφ : φ j = Homeomorph.refl _ := if_neg hj
      rw [hφ, hAtt j, if_neg hj]
      exact hTube j θ w
  have hPair (i : ι) (j : κ) :
      ∃ hfin' : {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att' j).core q.2}.Finite,
        (∀ q : SphereS2 × SphereS2, (belt i).core q.1 = (att' j).core q.2 →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt i) q.1)
            (annularLocalCoreMap4D (att' j) q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        annularSphereAlgInter orient (belt i) (att' j) hfin' =
          if j = a then -(annularSphereAlgInter orient (belt i) (att j) (hfin i j))
          else annularSphereAlgInter orient (belt i) (att j) (hfin i j) := by
    by_cases hj : j = a
    · rw [hAtt j, if_pos hj]
      obtain ⟨hf, he⟩ :=
        annularSphereAlgInter_reverseOrient_rightStep2 orient (belt i) (att j) (hfin i j)
      refine ⟨hf, ?_, by simpa only [if_pos hj] using he⟩
      intro q hq
      have hq' : (belt i).core q.1 = (att j).core (reflectX0SphereS2 q.2) := hq
      have hn := htr i j (q.1, reflectX0SphereS2 q.2) hq'
      rw [manifoldTransverseSign4D_annular_reverseOrient_rightStep2]
      exact neg_ne_zero.mpr hn
    · rw [hAtt j, if_neg hj]
      exact ⟨hfin i j, htr i j, by simp only [if_neg hj]⟩
  classical
  choose hf htr' he using hPair
  exact ⟨H', att', rfl, rfl, rfl, (fun j q => ⟨reparamModelH3 (H.hi_r₀_pos j) (φ j) q, rfl⟩),
    (fun _ _ => rfl), hAtt, hInj, hReg, hRange, hInactive, hTube', hf, htr', he⟩

end

#print axioms exists_sign_change_upperHalf_5d

end Poincare4DModern.Outer
