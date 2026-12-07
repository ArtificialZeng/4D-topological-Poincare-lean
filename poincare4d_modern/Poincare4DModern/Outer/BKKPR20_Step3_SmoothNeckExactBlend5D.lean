import Poincare4DModern.Outer.BKKPR20_Step3_A6_EuclideanNeckModel5D
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckSourceBounds5D
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapCoordinates5D

/-! The Euclidean blend applied to exact cap coordinates, with a uniform
source neck width. The source annulus and overlap strips, including allowed
off-disk normal parameters, all land in the embedded blend cylinder. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

theorem exists_euclidean_neck_exactBlend_4d
    {r_H r_box : ℝ} (hrH : 0 < r_H) (hrBox : 0 < r_box)
    (H₀ H₁ : Euc4 → Euc4)
    (hH₀_cd : ContDiffOn ℝ ∞ H₀ (Metric.ball 0 r_H))
    (hH₁_cd : ContDiffOn ℝ ∞ H₁ (Metric.ball 0 r_H))
    (hH₀_0 : H₀ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, -1])
    (hH₁_0 : H₁ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1])
    (P₀ P₁ : Euc 2 →L[ℝ] Euc 2)
    (hP₀_det : 0 < LinearMap.det P₀.toLinearMap) (hP₁_det : 0 < LinearMap.det P₁.toLinearMap)
    (Bx₀ Bx₁ Bt₀ Bt₁ : Euc 2)
    (K₀ K₁ : Euc 2 →L[ℝ] Euc 2)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hJ₀ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₀ w + x₂ • Bx₀ + t • Bt₀
      fderiv ℝ H₀ 0 z = euc2ProdToEuc4 (X, K₀ X + WithLp.toLp 2 ![a₀ * x₂, b₀ * x₂ + c₀ * t]))
    (hJ₁ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₁ w + x₂ • Bx₁ + t • Bt₁
      fderiv ℝ H₁ 0 z = euc2ProdToEuc4 (X, K₁ X + WithLp.toLp 2 ![a₁ * x₂, b₁ * x₂ + c₁ * t]))
    (lam₀ lam₁ : ℝ) (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1)
    : ∃ (εmax δ₀ : ℝ), 0 < εmax ∧ εmax ≤ 1 / 16 ∧ 0 < δ₀ ∧
      ∀ ε, 0 < ε → ε ≤ εmax → ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ Ψ : Euc4 → Euc4,
        ContDiff ℝ ∞ Ψ ∧
        (∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
          Ψ (euc2ProdToEuc4 (u, WithLp.toLp 2 ![ε*v 0,-1+ε*v 1])) =
            H₀ (euc2ProdToEuc4 (δ • blendCapMap lam₀ u,(δ*ε) • v))) ∧
        (∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
          Ψ (euc2ProdToEuc4 (u, WithLp.toLp 2 ![ε*v 0,1-ε*v 1])) =
            H₁ (euc2ProdToEuc4 (δ • blendCapMap lam₁ u,(δ*ε) • reflectV1Euc2CLE v))) ∧
        (∀ c : ℝ, (c = 1/2 ∨ c = -1/2) →
          ∀ (w : SphereS2) (v : Euc 2),
          |w.1 2-c| ≤ 9/64 → ‖v‖ ≤ 3/2 → 1/8 < 2*(w.1 2-c) →
          Ψ (neckModelMapZ c ε (w.1,v)) =
            H₀ (euc2ProdToEuc4 (δ • blendCapMap lam₀ (neckSourceHorizontal c w.1),
              (δ*ε) • v))) ∧
        (∀ c : ℝ, (c = 1/2 ∨ c = -1/2) →
          ∀ (w : SphereS2) (v : Euc 2),
          |w.1 2-c| ≤ 9/64 → ‖v‖ ≤ 3/2 → 2*(w.1 2-c) < -1/8 →
          Ψ (neckModelMapZ c ε (w.1,v)) =
            H₁ (euc2ProdToEuc4 (δ • blendCapMap lam₁ (neckSourceHorizontal c w.1),
              (δ*ε) • reflectV1Euc2CLE v))) ∧
        (∀ c : ℝ, (c = 1/2 ∨ c = -1/2) →
          Set.InjOn (fun w : SphereS2 => Ψ (neckModelMapZ c ε (w.1,0)))
            {w : SphereS2 | |w.1 2-c| ≤ 1/8}) ∧
        (∀ c : ℝ, (c = 1/2 ∨ c = -1/2) →
          ∀ p : SphereS2 × ClosedD2, |p.1.1 2-c| ≤ 1/8 →
          Function.Bijective (fderiv ℝ (fun z : Euc4 =>
            Ψ (neckModelMapZ c ε (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,
              (euc4ToEuc2Prod z).2)))
            (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1)))) ∧
        (∀ c : ℝ, (c = 1/2 ∨ c = -1/2) →
          ∀ (w : SphereS2) (v : Euc 2), |w.1 2-c| ≤ 9/64 → ‖v‖ ≤ 3/2 →
          let z := Ψ (neckModelMapZ c ε (w.1,v))
          ‖(euc4ToEuc2Prod z).1‖ < r_box ∧ |z 2| < r_box ∧ |z 3| < 1+r_box ∧
            (euc4ToEuc2Prod z).1 ≠ 0) := by
  have hcd (lam : ℝ) : ∀ δ > (0:ℝ), ContDiffOn ℝ ∞ (fun w => δ • blendCapMap lam w)
      {w : Euc 2 | ‖w‖ < 3} := by
    intro δ hδ w hw
    exact (((contDiffAt_blendCapMap_A6 (lam:=lam) hw).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).const_smul δ).contDiffWithinAt
  have hrem (lam : ℝ) : ∀ η > (0:ℝ), ∃ δ_c > (0:ℝ), ∀ δ,
      0 < δ → δ ≤ δ_c → ∀ w : Euc 2, ‖w‖ ≤ 5/2 →
      ‖δ • blendCapMap lam w - δ • blendCapMap lam w‖ ≤ η*δ ∧
      ‖fderiv ℝ (fun u => δ • blendCapMap lam u-δ • blendCapMap lam u) w‖ ≤ η*δ := by
    intro η hη
    refine ⟨1,by norm_num,?_⟩
    intro δ hδ hδle w hw
    have hz : (fun u => δ • blendCapMap lam u-δ • blendCapMap lam u) = (fun _ => (0:Euc 2)) := by
      funext u; exact sub_self _
    rw [hz]
    simp [mul_nonneg hη.le hδ.le]
  obtain ⟨εB,δ₀,hεB,hεBle,hδ₀,hblend⟩ :=
    exists_euclidean_neck_blend_4d_A6 hrH hrBox H₀ H₁ hH₀_cd hH₁_cd hH₀_0 hH₁_0
      P₀ P₁ hP₀_det hP₁_det Bx₀ Bx₁ Bt₀ Bt₁ K₀ K₁ a₀ a₁ b₀ b₁ c₀ c₁
      ha₀ ha₁ hc₀ hc₁ hJ₀ hJ₁ lam₀ lam₁ hlam₀ hlam₁
      (fun δ w => δ • blendCapMap lam₀ w) (fun δ w => δ • blendCapMap lam₁ w)
      (hcd lam₀) (hcd lam₁) (hrem lam₀) (hrem lam₁)
  obtain ⟨η,hη,hreg⟩ := exists_neckModelMapZ_uniform_width
  let εmax := min εB η
  have hεmax : 0<εmax := lt_min hεB hη
  have hεmaxB : εmax ≤ εB := min_le_left _ _
  have hεmaxη : εmax ≤ η := min_le_right _ _
  have hεmaxle : εmax ≤ 1/16 := hεmaxB.trans hεBle
  refine ⟨εmax,δ₀,hεmax,hεmaxle,hδ₀,?_⟩
  intro ε hε hemax δ hδ hδle
  have hεB' : ε ≤ εB := hemax.trans hεmaxB
  have hεη : ε ≤ η := hemax.trans hεmaxη
  have hεle : ε ≤ 1/16 := hemax.trans hεmaxle
  obtain ⟨Ψ,hsm,hlo,hhi,hinj,hbij,hbox,hshaft⟩ := hblend δ hδ hδle
  have hsource (c : ℝ) (hc : c = 1/2 ∨ c = -1/2) (w : SphereS2) (v : Euc 2)
      (hw : |w.1 2-c| ≤ 9/64) (hv : ‖v‖ ≤ 3/2) :
      let z := neckModelMapZ c ε (w.1,v)
      1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5/2 ∧
      |z 2| ≤ 2*εB ∧ |z 3| ≤ 1+2*εB := by
    obtain ⟨h1,h2,h3,h4⟩ := neckModelMapZ_blendCylinder hc hε hεle w v hw hv
    exact ⟨h1.le,h2.le,h3.le.trans (by linarith),h4.le.trans (by linarith)⟩
  have hflatlo (u v : Euc 2) (hu : ‖u‖≤5/2) (hv : ‖v‖≤3/2) :
      Ψ (euc2ProdToEuc4 (u, WithLp.toLp 2 ![ε*v 0,-1+ε*v 1])) =
        H₀ (euc2ProdToEuc4 (δ • blendCapMap lam₀ u,(δ*ε) • v)) := by
    let z := euc2ProdToEuc4 (u, WithLp.toLp 2 ![ε*v 0,-1+ε*v 1])
    have hcoord (i : Fin 2) : |v i| ≤ 3/2 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i : |v i|≤‖v‖).trans hv
    have h2 : |z 2|≤2*εB := by
      change |ε*v 0| ≤ _
      rw [abs_mul,abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hcoord 0) hε.le).trans (by linarith)
    have h3 : |z 3+1|≤2*εB := by
      change |-1+ε*v 1+1| ≤ _
      rw [show -1+ε*v 1+1=ε*v 1 by ring,abs_mul,abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hcoord 1) hε.le).trans (by linarith)
    have hh := hlo z (by simpa [z] using hu) h2 h3
    change Ψ z = H₀ (euc2ProdToEuc4 (δ • blendCapMap lam₀ u,(δ*ε) • v))
    rw [hh]
    apply congrArg H₀
    apply congrArg euc2ProdToEuc4
    apply Prod.ext
    · simp [z]
    · ext i;fin_cases i
      · change δ*(ε*v 0)=(δ*ε)*v 0; ring
      · change δ*(-1+ε*v 1+1)=(δ*ε)*v 1; ring
  have hflathi (u v : Euc 2) (hu : ‖u‖≤5/2) (hv : ‖v‖≤3/2) :
      Ψ (euc2ProdToEuc4 (u, WithLp.toLp 2 ![ε*v 0,1-ε*v 1])) =
        H₁ (euc2ProdToEuc4 (δ • blendCapMap lam₁ u,(δ*ε) • reflectV1Euc2CLE v)) := by
    let z := euc2ProdToEuc4 (u, WithLp.toLp 2 ![ε*v 0,1-ε*v 1])
    have hcoord (i : Fin 2) : |v i| ≤ 3/2 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i : |v i|≤‖v‖).trans hv
    have h2 : |z 2|≤2*εB := by
      change |ε*v 0| ≤ _
      rw [abs_mul,abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hcoord 0) hε.le).trans (by linarith)
    have h3 : |z 3-1|≤2*εB := by
      change |1-ε*v 1-1| ≤ _
      rw [show 1-ε*v 1-1=-(ε*v 1) by ring,abs_neg,abs_mul,abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (hcoord 1) hε.le).trans (by linarith)
    have hh := hhi z (by simpa [z] using hu) h2 h3
    change Ψ z = H₁ (euc2ProdToEuc4 (δ • blendCapMap lam₁ u,(δ*ε) • reflectV1Euc2CLE v))
    rw [hh]
    apply congrArg H₁
    apply congrArg euc2ProdToEuc4
    apply Prod.ext
    · simp [z]
    · ext i;fin_cases i
      · change δ*(ε*v 0)=(δ*ε)*v 0; ring
      · change δ*(1-ε*v 1-1)=(δ*ε)*(-v 1); ring
  refine ⟨Ψ,hsm,hflatlo,hflathi,?_,?_,?_,?_,?_⟩
  · intro c hc w v hw hv hflat
    have h2 := (hsource c hc w v hw hv).2.1
    have hcoord := neckModelMapZ_flat_lower (ε:=ε) w.1 v hflat
    rw [hcoord,euc4ToEuc2Prod_euc2ProdToEuc4] at h2
    rw [hcoord,hflatlo _ _ h2 hv]
  · intro c hc w v hw hv hflat
    have h2 := (hsource c hc w v hw hv).2.1
    have hcoord := neckModelMapZ_flat_upper (ε:=ε) w.1 v hflat
    rw [hcoord,euc4ToEuc2Prod_euc2ProdToEuc4] at h2
    rw [hcoord,hflathi _ _ h2 hv]
  · intro c hc w hw w' hw' he
    have hsrc (x : SphereS2) (hx : |x.1 2-c| ≤ 1/8) :
        neckModelMapZ c ε (x.1,0) ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 5/2 ∧
          |z 2| ≤ 2*εB ∧ |z 3| ≤ 1+2*εB} := by
      have hh := hsource c hc x 0 (hx.trans (by norm_num)) (by simp <;> norm_num)
      exact hh.2
    have hz := hinj (hsrc w hw) (hsrc w' hw') he
    have hLat (x : SphereS2) (hx : |x.1 2-c| ≤ 1/8) : |x.1 2| < 1 := by
      have hh := abs_le.mp hx
      rcases hc with hc|hc <;> rw [hc] at hh <;> exact abs_lt.mpr ⟨by linarith,by linarith⟩
    exact neckModelMapZ_core_injOn c ε (hLat w hw) (hLat w' hw') hz
  · intro c hc p hp
    let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1)
    let g : Euc4 → Euc4 := fun z =>
      neckModelMapZ c ε (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)
    have hg0 : g z₀ = neckModelMapZ c ε (p.1.1,p.2.1) := by simp [g,z₀,sphereLocalParam4D_apply_coord]
    have hlat : |p.1.1 2|<1 := by
      have hh := abs_le.mp hp
      rcases hc with hc|hc <;> rw [hc] at hh <;> exact abs_lt.mpr ⟨by linarith,by linarith⟩
    have hρ : 0<p.1.1 0^2+p.1.1 1^2 := by
      have hs := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp p.1.2)
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at hs
      simp only [Real.norm_eq_abs,sq_abs,one_pow] at hs
      have hh := abs_lt.mp hlat
      nlinarith [mul_pos (show 0<1-p.1.1 2 by linarith) (show 0<1+p.1.1 2 by linarith)]
    have hp0 : sphereLocalParam4D p.1 (euc4ToEuc2Prod z₀).1 = p.1.1 := by
      simp [z₀,sphereLocalParam4D_apply_coord]
    have hgd_cd : ContDiffAt ℝ ∞ g z₀ := by
      refine ContDiffAt.comp (g := neckModelMapZ c ε) (f := fun z : Euc4 =>
        (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)) z₀
        (contDiffAt_neckModelMapZ c ε (by rw [hp0];exact hρ)) ?_
      exact (((contDiff_sphereLocalParam4D p.1).comp euc4ToEuc2ProdCLE_A6.contDiff.fst).prodMk
        euc4ToEuc2ProdCLE_A6.contDiff.snd).contDiffAt
    have hb := hreg ε hε hεη c hc p hp
    obtain ⟨_,hs1,hs2,hs3⟩ := hsource c hc p.1 p.2.1 (hp.trans (by norm_num))
      ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
    have hbΨ := hbij (neckModelMapZ c ε (p.1.1,p.2.1)) hs1 hs2 hs3
    change Function.Bijective (fderiv ℝ (Ψ ∘ g) z₀)
    rw [fderiv_comp z₀ (hsm.differentiable (by simp) _) (hgd_cd.differentiableAt (by simp)),hg0]
    exact hbΨ.comp hb
  · intro c hc w v hw hv
    obtain ⟨h1,h2,h3,h4⟩ := hsource c hc w v hw hv
    obtain ⟨hB1,hB2,hB3⟩ := hbox _ h2 h3 h4
    exact ⟨hB1,hB2,hB3,hshaft _ h1 h2 h3 h4⟩

#print axioms exists_euclidean_neck_exactBlend_4d

end Poincare4DModern.Outer
