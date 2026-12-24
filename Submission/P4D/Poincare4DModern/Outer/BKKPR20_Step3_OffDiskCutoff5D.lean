import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalStep3Bridge5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A modification of an annular sphere's chosen extension outside the closed
normal disk preserves the framing and all local framing differential data. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-- Identity on a neighborhood of the unit disk, zero outside the disk of
radius two. -/
def offDiskNormalCutoff (v : Euc 2) : Euc 2 :=
  (1 - Real.smoothTransition (‖v‖ ^ 2 - 2)) • v

lemma contDiff_offDiskNormalCutoff : ContDiff ℝ ∞ offDiskNormalCutoff := by
  unfold offDiskNormalCutoff
  exact (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const))).smul contDiff_id

lemma offDiskNormalCutoff_eq_self {v : Euc 2} (hv : ‖v‖ ^ 2 ≤ 2) :
    offDiskNormalCutoff v = v := by
  unfold offDiskNormalCutoff
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : ‖v‖ ^ 2 - 2 ≤ 0)]
  simp

lemma offDiskNormalCutoff_eq_zero {v : Euc 2} (hv : 2 ≤ ‖v‖) :
    offDiskNormalCutoff v = 0 := by
  unfold offDiskNormalCutoff
  rw [Real.smoothTransition.one_of_one_le (by nlinarith : 1 ≤ ‖v‖ ^ 2 - 2)]
  simp

section Sphere

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- Retain the exact framing on the closed normal disk while replacing the
annular extension outside it. -/
def AnnularCInfFramedSphere.offDiskCutoff (L : AnnularCInfFramedSphere M K) :
    AnnularCInfFramedSphere M K :=
  { toFramedImmersedSphere := L.toFramedImmersedSphere
    extMap := fun p => L.extMap (p.1, offDiskNormalCutoff p.2)
    contMDiffOn_extMap := L.contMDiffOn_extMap.comp
      (contDiff_fst.prodMk (contDiff_offDiskNormalCutoff.comp contDiff_snd)).contMDiff.contMDiffOn
      (fun _ hp => ⟨hp.1, trivial⟩)
    extMap_eq := fun x v => by
      have hv := mem_closedBall_zero_iff.mp v.2
      rw [offDiskNormalCutoff_eq_self (by nlinarith [norm_nonneg v.1] : ‖v.1‖ ^ 2 ≤ 2)]
      exact L.extMap_eq x v }

@[simp] theorem AnnularCInfFramedSphere.offDiskCutoff_framing
    (L : AnnularCInfFramedSphere M K) : L.offDiskCutoff.framing = L.framing := rfl

@[simp] theorem AnnularCInfFramedSphere.offDiskCutoff_core
    (L : AnnularCInfFramedSphere M K) : L.offDiskCutoff.core = L.core := rfl

theorem AnnularCInfFramedSphere.offDiskCutoff_coreMap
    (L : AnnularCInfFramedSphere M K) (w : SphereS2) :
    annularSphereLocalCoreMap4D L.offDiskCutoff w = annularSphereLocalCoreMap4D L w := by
  funext u
  change L.extMap (sphereLocalParam4D w u, offDiskNormalCutoff 0) =
    L.extMap (sphereLocalParam4D w u, 0)
  rw [offDiskNormalCutoff_eq_self (by simp)]

/-- Far outside the disk, the modified extension equals the original core
at every sphere parameter. -/
theorem AnnularCInfFramedSphere.offDiskCutoff_extMap_large
    (L : AnnularCInfFramedSphere M K) (w : SphereS2) (v : Euc 2) (hv : 2 ≤ ‖v‖) :
    L.offDiskCutoff.extMap (w.1, v) = L.core w := by
  change L.extMap (w.1, offDiskNormalCutoff v) = L.core w
  rw [offDiskNormalCutoff_eq_zero hv]
  exact L.extMap_eq w ⟨0, mem_closedBall_self zero_le_one⟩

/-- This modification preserves the full framing differential, including at
the boundary of the closed disk, because it is the identity on a larger open
normal disk. -/
theorem AnnularCInfFramedSphere.offDiskCutoff_fderiv
    (L : AnnularCInfFramedSphere M K) (w : SphereS2) (v : ClosedD2) :
    fderiv ℝ (chartAt Euc4 (L.offDiskCutoff.framing (w, v)) ∘
      annularSphereLocalFramedMap4D L.offDiskCutoff w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)) =
    fderiv ℝ (chartAt Euc4 (L.framing (w, v)) ∘ annularSphereLocalFramedMap4D L w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)) := by
  rw [L.offDiskCutoff_framing]
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
  have hnorm : ‖(euc4ToEuc2Prod z₀).2‖ ^ 2 < 2 := by
    dsimp only [z₀]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv := mem_closedBall_zero_iff.mp v.2
    nlinarith [norm_nonneg v.1]
  have hc : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖ ^ 2) :=
    ((continuous_snd.comp continuous_euc4ToEuc2Prod).norm).pow 2
  have hev : (chartAt Euc4 (L.framing (w, v)) ∘
      annularSphereLocalFramedMap4D L.offDiskCutoff w) =ᶠ[𝓝 z₀]
      (chartAt Euc4 (L.framing (w, v)) ∘ annularSphereLocalFramedMap4D L w) := by
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hnorm] with z hz
    change ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2 at hz
    change (chartAt Euc4 (L.framing (w, v)))
      (L.extMap (sphereLocalParam4D w (euc4ToEuc2Prod z).1,
        offDiskNormalCutoff (euc4ToEuc2Prod z).2)) =
      (chartAt Euc4 (L.framing (w, v)))
        (L.extMap (sphereLocalParam4D w (euc4ToEuc2Prod z).1,
          (euc4ToEuc2Prod z).2))
    rw [offDiskNormalCutoff_eq_self hz.le]
  exact hev.fderiv_eq

end Sphere

#print axioms AnnularCInfFramedSphere.offDiskCutoff
#print axioms AnnularCInfFramedSphere.offDiskCutoff_framing
#print axioms AnnularCInfFramedSphere.offDiskCutoff_core
#print axioms AnnularCInfFramedSphere.offDiskCutoff_coreMap
#print axioms AnnularCInfFramedSphere.offDiskCutoff_fderiv
#print axioms AnnularCInfFramedSphere.offDiskCutoff_extMap_large

end Poincare4DModern.Outer
