import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusPunctureReparam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedWhitneyCharts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Smooth change of the Whitney base parameter from the protected radius to
a raised band. The normal disk and all parameters of radius at least one half
are fixed. The change of variables pulls back the actual embedded body and
quarter charts of the original protected data. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

structure CdxAstra25BandParam (b : ℝ) extends SwarmInteriorPunctureParam where
  zero : ψ.toEquiv 0 = 0
  lt_band_iff : ∀ u : Euc 2, ‖ψ.toEquiv u‖ < b ↔ ‖u‖ < 7 / 16

/-- Conjugate the inverse of the unit-disk radial shrink by dilation by
the raised radius. On the closed inner disk the forward map is linear. -/
theorem cdxAstra25_exists_bandParam {b : ℝ} (hlo : (7:ℝ)/16 ≤ b) (hhi : b < 1/2) :
    Nonempty (CdxAstra25BandParam b) := by
  rcases hlo.eq_or_lt with he | hs
  · subst b
    exact ⟨⟨⟨SmoothEucDiffeo.refl 2,fun _ _ => rfl⟩,rfl,fun _ => Iff.rfl⟩⟩
  have hb : 0 < b := by linarith
  let ε := (7 / 16 : ℝ) / b
  have he0 : 0 < ε := div_pos (by norm_num) hb
  have he1 : ε < 1 := (div_lt_one hb).mpr hs
  have hscale : ε * b = 7/16 := div_mul_cancel₀ _ hb.ne'
  let L := (1/2:ℝ) / b
  have hL : 1 < L := (one_lt_div hb).mpr hhi
  obtain ⟨F,hF,hcd,hci,hout,_⟩ := exists_radialShrink2DR_diffeo hL he0 he1
  let f : SmoothEucDiffeo 2 := ⟨F.toEquiv,hcd,hci⟩
  let s := swarmNormalScale2D b hb
  let p := (s.symm.trans f.symm).trans s
  have hforward (u : Euc 2) : p.toEquiv u = b • F.symm (b⁻¹ • u) := rfl
  have hinverse (u : Euc 2) : p.toEquiv.symm u = b • F (b⁻¹ • u) := rfl
  have normScale (u : Euc 2) : ‖b⁻¹ • u‖ = ‖u‖ / b := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),div_eq_inv_mul]
  have invInner (u : Euc 2) (hu : ‖u‖ ≤ b) : p.toEquiv.symm u = ε • u := by
    rw [hinverse,hF,radialShrink2DR_on_unit hL
      (show ‖b⁻¹ • u‖ ≤ 1 by rw [normScale,div_le_one hb]; exact hu),smul_smul,smul_smul]
    congr 1
    field_simp
  have fwdInner (u : Euc 2) (hu : ‖u‖ ≤ 7/16) : p.toEquiv u = ε⁻¹ • u := by
    apply p.toEquiv.symm.injective
    rw [Equiv.symm_apply_apply,invInner,smul_smul,mul_inv_cancel₀ he0.ne',one_smul]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he0.le),← div_eq_inv_mul,div_le_iff₀ he0,mul_comm, hscale]
    exact hu
  refine ⟨⟨⟨p,fun u hu => ?_⟩,?_,fun u => ⟨?_,?_⟩⟩⟩
  · rw [hforward,(hout _ (show L ≤ ‖b⁻¹ • u‖ by rw [normScale]; exact div_le_div_of_nonneg_right hu hb.le)).2,
      smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
  · rw [fwdInner 0 (by norm_num),smul_zero]
  · intro hu
    have h := congrArg norm (invInner (p.toEquiv u) hu.le)
    rw [Equiv.symm_apply_apply,norm_smul,Real.norm_of_nonneg he0.le] at h
    rw [h,← hscale]
    exact mul_lt_mul_of_pos_left hu he0
  · intro hu
    rw [fwdInner u hu.le,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he0.le),← div_eq_inv_mul,div_lt_iff₀ he0,
      mul_comm,hscale]
    exact hu

def cdxAstra25_bandParam {b : ℝ} (hlo : (7:ℝ)/16 ≤ b) (hhi : b < 1/2) :
    CdxAstra25BandParam b := Classical.choice (cdxAstra25_exists_bandParam hlo hhi)

/-- Pull an embedded parameter disk back through the smooth change of base. -/
def cdxAstra25_pullbackEmbeddedDisc (a : SwarmInteriorPunctureParam) (D : EmbeddedDisc2D) :
    EmbeddedDisc2D where
  φ := a.ψ.toEquiv.symm ∘ D.φ
  φ_inv := D.φ_inv ∘ a.ψ.toEquiv
  openImg := a.ψ.toEquiv ⁻¹' D.openImg
  isOpen_img := D.isOpen_img.preimage a.ψ.contDiff_toFun.continuous
  cd_φ := a.ψ.contDiff_invFun.comp_contDiffOn D.cd_φ
  cd_inv := D.cd_inv.comp a.ψ.contDiff_toFun.contDiffOn (fun _ h => h)
  maps_to := by
    rw [image_comp,D.maps_to]
    ext x
    exact ⟨fun ⟨y,hy,he⟩ => he ▸ (by simpa using hy),
      fun hx => ⟨a.ψ.toEquiv x,hx,a.ψ.toEquiv.symm_apply_apply x⟩⟩
  left_inv := fun u hu => by simpa only [comp_apply,Equiv.apply_symm_apply] using D.left_inv u hu
  right_inv := fun x hx => by
    simp only [comp_apply,D.right_inv _ hx,Equiv.symm_apply_apply]

theorem cdxAstra25_mem_pullbackEmbeddedDisc (a : SwarmInteriorPunctureParam)
    (D : EmbeddedDisc2D) (x : Euc 2) :
    x ∈ (cdxAstra25_pullbackEmbeddedDisc a D).disc ↔ a.ψ.toEquiv x ∈ D.disc := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,(a.ψ.toEquiv.apply_symm_apply _).symm⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨y,hy,(congrArg a.ψ.toEquiv.symm he).trans (a.ψ.toEquiv.symm_apply_apply x)⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {b : ℝ}

/-- The pulled-back body disk lies below the normalized band and contains the
complete closed-torus trace. -/
theorem cdxAstra25_band_body_disc_core (hc : CdxAstra25ProtectedWhitneyCharts Qv)
    (k : Qv.Q.S.κ) (a : CdxAstra25BandParam b) (hlo : (7:ℝ)/16 ≤ b) :
    ∃ D : EmbeddedDisc2D, D.disc ⊆ ball (0 : Euc 2) (7/16) ∧
      (∀ x : ClosedD2, (Qv.Q.S.whitney k).core (a.discEquiv x) ∈ Qv.swarmClosedTorusCarrier k →
        x.1 ∈ D.disc) ∧
      (∀ x : ClosedD2, x.1 ∈ D.disc → (Qv.Q.S.whitney k).core (a.discEquiv x) ∈
        (Qv.Q.cornerChart k).chart.scaledEmbed ''
          (DiffTop.ModelWhitneyQuarter ∩ closedBall (0 : Euc4) 4)) ∧
      (∀ x y : ClosedD2, x.1 ∈ D.disc → y.1 ∈ D.disc →
        (Qv.Q.S.whitney k).core (a.discEquiv x) = (Qv.Q.S.whitney k).core (a.discEquiv y) → x = y) := by
  obtain ⟨D,hD,hmem,hquarter,hinj⟩ := hc.body_disc_core k
  let e := a.toSwarmInteriorPunctureParam
  refine ⟨cdxAstra25_pullbackEmbeddedDisc e D,?_,?_,?_,?_⟩
  · intro u hu
    exact mem_ball_zero_iff.mpr ((a.lt_band_iff u).mp
      ((mem_ball_zero_iff.mp (hD ((cdxAstra25_mem_pullbackEmbeddedDisc e D u).mp hu))).trans_le hlo))
  · intro x hx
    exact (cdxAstra25_mem_pullbackEmbeddedDisc e D x.1).mpr (hmem (a.discEquiv x) hx)
  · intro x hx
    exact hquarter (a.discEquiv x) ((cdxAstra25_mem_pullbackEmbeddedDisc e D x.1).mp hx)
  · intro x y hx hy he
    exact a.discEquiv.injective (hinj _ _ ((cdxAstra25_mem_pullbackEmbeddedDisc e D x.1).mp hx)
      ((cdxAstra25_mem_pullbackEmbeddedDisc e D y.1).mp hy) he)

/-- Global injectivity at every own-carrier point is invariant under the
coordinate change on the closed disk. -/
theorem cdxAstra25_band_body_own_inj (hc : CdxAstra25ProtectedWhitneyCharts Qv)
    (k : Qv.Q.S.κ) (a : CdxAstra25BandParam b) (x y : ClosedD2)
    (hx : (Qv.Q.S.whitney k).core (a.discEquiv x) ∈ Qv.swarmClosedTorusCarrier k)
    (hxy : (Qv.Q.S.whitney k).core (a.discEquiv x) = (Qv.Q.S.whitney k).core (a.discEquiv y)) :
    x = y := a.discEquiv.injective (hc.body_own_core_inj k _ _ hx hxy)

/-- Pulling back the quarter chart preserves its exact formula, inverse
coordinate bound, and avoidance of zero. -/
theorem cdxAstra25_band_body_quarter_chart (hc : CdxAstra25ProtectedWhitneyCharts Qv)
    (k : Qv.Q.S.κ) (a : CdxAstra25BandParam b) (hlo : (7:ℝ)/16 ≤ b) :
    ∃ D : EmbeddedDisc2D, D.openImg ⊆ ball (0 : Euc 2) (7/16) ∧
      (0 : Euc 2) ∉ D.openImg ∧
      (∀ x : ClosedD2, (Qv.Q.S.whitney k).core (a.discEquiv x) ∈ Qv.swarmClosedTorusCarrier k →
        x.1 ∈ D.openImg ∧ ‖D.φ_inv x.1‖ ^ 2 ≤ 25/128) ∧
      (∀ u : Euc 2, u ∈ ball (0 : Euc 2) 2 →
        discCoreMap4D (Qv.Q.S.whitney k) (a.ψ.toEquiv (D.φ u)) =
          (Qv.Q.cornerChart k).chart.scaledEmbed
            (WithLp.toLp 2 ![1 + (1/20 : ℝ) * u 0, 0, 1 + (1/20 : ℝ) * u 1, 0])) := by
  obtain ⟨D,hD,hzero,hcov,hquarter⟩ := hc.body_quarter_chart k
  refine ⟨cdxAstra25_pullbackEmbeddedDisc a.toSwarmInteriorPunctureParam D,?_,?_,?_,?_⟩
  · intro u hu
    exact mem_ball_zero_iff.mpr ((a.lt_band_iff u).mp ((mem_ball_zero_iff.mp (hD hu)).trans_le hlo))
  · change a.ψ.toEquiv 0 ∉ D.openImg
    rwa [a.zero]
  · exact fun x hx => hcov (a.discEquiv x) hx
  · intro u hu
    change discCoreMap4D _ (a.ψ.toEquiv (a.ψ.toEquiv.symm (D.φ u))) = _
    rw [Equiv.apply_symm_apply]
    exact hquarter u hu

#print axioms cdxAstra25_band_body_disc_core
#print axioms cdxAstra25_band_body_own_inj
#print axioms cdxAstra25_band_body_quarter_chart
#print axioms cdxAstra25_bandParam
#print axioms cdxAstra25_mem_pullbackEmbeddedDisc
end Poincare4DModern.Core
