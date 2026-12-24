import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckConcreteBlend5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckRemovedCaps5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact flat strip equations for the concrete A6 witness, preserving the
same witness required for actual cap clearance. The local chart argument is
inside the original endpoint chart ball for every allowed off-disc normal. -/

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer
namespace NeckBlendData_A6

theorem exists_concrete_flatStrips (D : NeckBlendData_A6) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∀ ε, 0<ε → ε≤D.ε →
      (∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
        let x := euc2ProdToEuc4 (D.cap₀ δ u,(δ*ε) • v)
        D.Φ_final δ (euc2ProdToEuc4 (u,WithLp.toLp 2 ![ε*v 0,-1+ε*v 1])) = D.H₀ x ∧
        ‖x‖≤D.r_H/2) ∧
      (∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
        let x := euc2ProdToEuc4 (D.cap₁ δ u,(δ*ε) • reflectV1Euc2CLE v)
        D.Φ_final δ (euc2ProdToEuc4 (u,WithLp.toLp 2 ![ε*v 0,1-ε*v 1])) = D.H₁ x ∧
        ‖x‖≤D.r_H/2) := by
  obtain ⟨d,hd,hblend⟩ := D.exists_concrete_blend_of_data
  obtain ⟨d',hd',hsmall⟩ := D.exists_Etot_small 1 one_pos
  refine ⟨min d d',lt_min hd hd',?_⟩
  intro δ hδ hδle ε hε hεle
  obtain ⟨_,hlo,hhi,_,_,_,_⟩ := hblend δ hδ (hδle.trans (min_le_left _ _))
  have hsm := hsmall δ hδ (hδle.trans (min_le_right _ _))
  constructor
  · intro u v hu hv
    let z := euc2ProdToEuc4 (u,WithLp.toLp 2 ![ε*v 0,-1+ε*v 1])
    have hcoord (i : Fin 2) : |v i| ≤ 3/2 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i : |v i|≤‖v‖).trans hv
    have h2 : |z 2|≤2*D.ε := by
      change |ε*v 0| ≤ _
      rw [abs_mul,abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hcoord 0) hε.le).trans (by linarith)
    have h3 : |z 3+1|≤2*D.ε := by
      change |-1+ε*v 1+1| ≤ _
      rw [show -1+ε*v 1+1=ε*v 1 by ring,abs_mul,abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hcoord 1) hε.le).trans (by linarith)
    have h1 : (euc4ToEuc2Prod z).1=u := by simp [z]
    have hz : z∈D.B_cyl := ⟨h1 ▸ hu,h2,abs_le.mpr ⟨by linarith [(abs_le.mp h3).1],by linarith [(abs_le.mp h3).2]⟩⟩
    have heq : euc2ProdToEuc4 (D.cap₀ δ (euc4ToEuc2Prod z).1,WithLp.toLp 2 ![δ*z 2,δ*(z 3+1)]) =
        euc2ProdToEuc4 (D.cap₀ δ u,(δ*ε) • v) := by
      apply congrArg euc2ProdToEuc4
      apply Prod.ext
      · rw [h1]
      · ext i;fin_cases i
        · change δ*(ε*v 0)=(δ*ε)*v 0; ring
        · change δ*(-1+ε*v 1+1)=(δ*ε)*v 1; ring
    have hh := hlo z hz.1 h2 h3
    rw [heq] at hh
    have hb := (hsm z hz).2.2.1
    rw [heq] at hb
    exact ⟨hh,hb⟩
  · intro u v hu hv
    let z := euc2ProdToEuc4 (u,WithLp.toLp 2 ![ε*v 0,1-ε*v 1])
    have hcoord (i : Fin 2) : |v i| ≤ 3/2 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i : |v i|≤‖v‖).trans hv
    have h2 : |z 2|≤2*D.ε := by
      change |ε*v 0| ≤ _
      rw [abs_mul,abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hcoord 0) hε.le).trans (by linarith)
    have h3 : |z 3-1|≤2*D.ε := by
      change |1-ε*v 1-1| ≤ _
      rw [show 1-ε*v 1-1=-(ε*v 1) by ring,abs_neg,abs_mul,abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hcoord 1) hε.le).trans (by linarith)
    have h1 : (euc4ToEuc2Prod z).1=u := by simp [z]
    have hz : z∈D.B_cyl := ⟨h1 ▸ hu,h2,abs_le.mpr ⟨by linarith [(abs_le.mp h3).1],by linarith [(abs_le.mp h3).2]⟩⟩
    have heq : euc2ProdToEuc4 (D.cap₁ δ (euc4ToEuc2Prod z).1,WithLp.toLp 2 ![δ*z 2,δ*(z 3-1)]) =
        euc2ProdToEuc4 (D.cap₁ δ u,(δ*ε) • reflectV1Euc2CLE v) := by
      apply congrArg euc2ProdToEuc4
      apply Prod.ext
      · rw [h1]
      · ext i;fin_cases i
        · change δ*(ε*v 0)=(δ*ε)*v 0; ring
        · change δ*(1-ε*v 1-1)=(δ*ε)*(-v 1); ring
    have hh := hhi z hz.1 h2 h3
    rw [heq] at hh
    have hb := (hsm z hz).2.2.2
    rw [heq] at hb
    exact ⟨hh,hb⟩

/-- Entire original source neck with its off-disc overlap norms lies in the
actual blend cylinder whenever its chosen width is no larger. -/
theorem neck_source_mem_cyl (D : NeckBlendData_A6) {c ε : ℝ}
    (hc : c=1/2 ∨ c= -1/2) (hε : 0<ε) (hεle : ε≤D.ε)
    (w : SphereS2) (v : Euc 2) (hw : |w.1 2-c|≤9/64) (hv : ‖v‖≤3/2) :
    neckModelMapZ c ε (w.1,v) ∈ D.B_cyl := by
  obtain ⟨_,hh,h₂,h₃⟩ := neckModelMapZ_blendCylinder hc hε (hεle.trans D.ε_le) w v hw hv
  exact ⟨hh.le,h₂.le.trans (by linarith),h₃.le.trans (by linarith)⟩

end NeckBlendData_A6
#print axioms NeckBlendData_A6.exists_concrete_flatStrips
#print axioms NeckBlendData_A6.neck_source_mem_cyl
end Poincare4DModern.Outer
