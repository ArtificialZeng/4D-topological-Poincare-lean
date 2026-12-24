import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_ActiveEndToEndBridge5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 data assembly and slab control under identity reindexing

The slab bounds only involve the actual collar and handle maps, which are not changed by
identity reindexing. No equality of the entire dependent cobordism structure is needed.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
  {c₂ c₃ : ℕ → ℕ}

def regular23SlabControl_reindex_refl
    {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    {R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
      (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))}
    (ctrl : Regular23SlabControl5D Wctrl R) :
    Regular23SlabControl5D Wctrl (reindexRegular23Cobordism5D R (Equiv.refl _) (Equiv.refl _)) where
  K := ctrl.K
  bot_eq := ctrl.bot_eq
  collarLo_ctrl := ctrl.collarLo_ctrl
  h2_ctrl := ctrl.h2_ctrl
  collarMid_ctrl := ctrl.collarMid_ctrl
  h3_ctrl := ctrl.h3_ctrl
  collarHi_ctrl := ctrl.collarHi_ctrl

/-- The final bridge datum can be assembled from a single slab-controlled regular cobordism
whose actual tubes agree with the annular framings with the displayed positive scaling constants.
Injectivity of the cores is a consequence of the exact parameterized tube identities. -/
def BKKPR20Step2Data5D.ofSigmaGeometry
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m)))
    (ctrl : Regular23SlabControl5D Wctrl R)
    (orient : SmoothOrientation4D M_mid)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ m : ℕ, Fin (c₃ m)) → AnnularCInfFramedSphere M_mid ∅)
    (hbelt_bij : ∀ i (θ : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((belt i).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (belt i) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))))
    (hatt_bij : ∀ j (θ : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((att j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (att j) θ)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))))
    (cS : (Σ n : ℕ, Fin (c₂ n)) → ℝ)
    (hcS_pos : ∀ i, 0 < cS i)
    (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : (Σ m : ℕ, Fin (c₃ m)) → ℝ)
    (hcT_pos : ∀ j, 0 < cT j)
    (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : Σ n : ℕ, Fin (c₂ n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (belt i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : Σ m : ℕ, Fin (c₃ m)) (θ : unitSphere 3) (v : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, v) = (att j).framing (θ, ⟨cT j • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hv : ‖v.1‖ ≤ 2 := mem_closedBall_zero_iff.mp v.2
        nlinarith only [hv, hcT_pos j, hcT_le j]⟩))
    (perm : (Σ n : ℕ, Fin (c₂ n)) ≃ (Σ m : ℕ, Fin (c₃ m)))
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt i) q.1)
        (annularSphereLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (hkronecker : ∀ i j,
      letI : DecidableEq (Σ m : ℕ, Fin (c₃ m)) := Classical.decEq _
      annularAlgInter orient (belt i) (att j) (hfin i j) = if perm i = j then 1 else 0) :
    BKKPR20Step2Data5D hU Wctrl orient := by
  let z : Metric.closedBall (0 : Euc 2) 2 := ⟨0, mem_closedBall_self (by norm_num)⟩
  have hlo_core (i : Σ n : ℕ, Fin (c₂ n)) (θ : SphereS2) :
      R.loTube i (z, θ) = (belt i).core θ := by
    have he := hloTube_eq i z θ
    refine he.trans ?_
    change (belt i).framing (θ, ⟨cS i • (0 : Euc 2), _⟩) =
      (belt i).framing (θ, ⟨0, _⟩)
    exact congrArg (fun p : SphereS2 × ClosedD2 => (belt i).framing p)
      (Prod.ext rfl (Subtype.ext (smul_zero _)))
  have hhi_core (j : Σ m : ℕ, Fin (c₃ m)) (θ : SphereS2) :
      R.hiTube j (θ, z) = (att j).core θ := by
    have he := hhiTube_eq j θ z
    refine he.trans ?_
    change (att j).framing (θ, ⟨cT j • (0 : Euc 2), _⟩) =
      (att j).framing (θ, ⟨0, _⟩)
    exact congrArg (fun p : SphereS2 × ClosedD2 => (att j).framing p)
      (Prod.ext rfl (Subtype.ext (smul_zero _)))
  exact
    { ι := Σ n : ℕ, Fin (c₂ n)
      κ := Σ m : ℕ, Fin (c₃ m)
      R := R
      c₂ := c₂
      c₃ := c₃
      eι := Equiv.refl _
      eκ := Equiv.refl _
      ctrl := regular23SlabControl_reindex_refl ctrl
      bot_eq := ctrl.bot_eq
      belt := belt
      att := att
      hbelt_inj := fun i x y hxy => congrArg Prod.snd
        (R.injective_loTube i ((hlo_core i x).trans (hxy.trans (hlo_core i y).symm)))
      hatt_inj := fun j x y hxy => congrArg Prod.fst
        (R.injective_hiTube j ((hhi_core j x).trans (hxy.trans (hhi_core j y).symm)))
      hbelt_bij := hbelt_bij
      hatt_bij := hatt_bij
      cS := cS
      hcS_pos := hcS_pos
      hcS_le := hcS_le
      cT := cT
      hcT_pos := hcT_pos
      hcT_le := hcT_le
      hloTube_eq := hloTube_eq
      hhiTube_eq := hhiTube_eq
      perm := perm
      hfin := hfin
      htrans := htrans
      hkronecker := hkronecker }

end

#print axioms regular23SlabControl_reindex_refl
#print axioms BKKPR20Step2Data5D.ofSigmaGeometry

end Poincare4DModern.Outer
