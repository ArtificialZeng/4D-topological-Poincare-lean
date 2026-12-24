import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RerootedCarrier4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A global smooth radial contraction of the disk that is identically
the identity on the compact puncture region and linear near the new root.
It is obtained by rescaling the already verified radial shrink map and
taking its inverse, rather than postulating a disk isotopy. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

theorem swarm_exists_radial_root_compression {a s : ℝ}
    (ha : 0 < a) (has : a < s) (hs : s < 1) :
    ∃ (e : Euc2 ≃ₜ Euc2) (b : ℝ),
      b < 1 ∧ ContDiff ℝ ∞ (e : Euc2 → Euc2) ∧
      ContDiff ℝ ∞ (e.symm : Euc2 → Euc2) ∧
      (∀ u, ‖u‖ ≤ a → e u = u ∧ e.symm u = u) ∧
      (∀ u, b ≤ ‖u‖ → e u = s • u) ∧
      e '' ClosedD2 = closedBall (0:Euc2) s ∧
      e '' OpenD2 = ball (0:Euc2) s := by
  let q := (a+s)/2
  have haq : a < q := by dsimp [q]; linarith
  have hqs : q < s := by dsimp [q]; linarith
  have hsp : 0 < s := ha.trans has
  obtain ⟨f,hf,hfcd,hficd,hfout,hfin⟩ :=
    exists_radialShrink2DR_diffeo (R_buf := q/a) (ε := s)
      ((one_lt_div ha).mpr haq) hsp hs
  let E : Euc2 ≃ₜ Euc2 :=
    (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')).trans
      (f.trans (Homeomorph.smulOfNeZero (a/s) (div_ne_zero ha.ne' hsp.ne')))
  have hE (u : Euc2) : E u = (a/s) • f (a⁻¹ • u) := rfl
  have hEcd : ContDiff ℝ ∞ (E : Euc2 → Euc2) := by
    change ContDiff ℝ ∞ (fun u : Euc2 => (a/s) • f (a⁻¹ • u))
    exact (hfcd.comp ((contDiff_id : ContDiff ℝ ∞ (id : Euc2 → Euc2)).const_smul a⁻¹)).const_smul (a/s)
  have hEicd : ContDiff ℝ ∞ (E.symm : Euc2 → Euc2) := by
    change ContDiff ℝ ∞ (fun u : Euc2 => a⁻¹⁻¹ • f.symm ((a/s)⁻¹ • u))
    exact (hficd.comp ((contDiff_id : ContDiff ℝ ∞ (id : Euc2 → Euc2)).const_smul (a/s)⁻¹)).const_smul (a⁻¹⁻¹)
  have hEinner (u : Euc2) (hu : ‖u‖ ≤ a) : E u = u := by
    have h1 : ‖a⁻¹ • u‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_le_iff₀ ha,mul_one]
      exact hu
    rw [hE,hf,radialShrink2DR_on_unit ((one_lt_div ha).mpr haq) h1,smul_smul,smul_smul]
    rw [show a/s*s*a⁻¹ = 1 by field_simp [ha.ne',hsp.ne'],one_smul]
  have hEouter (u : Euc2) (hu : q ≤ ‖u‖) : E u = s⁻¹ • u := by
    have h1 : q/a ≤ ‖a⁻¹ • u‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hu ha.le
    rw [hE,(hfout _ h1).1,smul_smul]
    rw [show a/s*a⁻¹ = s⁻¹ by field_simp [ha.ne',hsp.ne']]
  let e := E.symm
  let b := q/s
  have hb : b < 1 := (div_lt_one hsp).mpr hqs
  have heOuter (u : Euc2) (hu : b ≤ ‖u‖) : e u = s • u := by
    have hq : q ≤ ‖s • u‖ := by
      rw [norm_smul,Real.norm_of_nonneg hsp.le]
      exact (div_le_iff₀ hsp).mp hu |>.trans_eq (mul_comm _ _)
    apply E.injective
    change E (E.symm u) = E (s • u)
    rw [E.apply_symm_apply,hEouter _ hq,inv_smul_smul₀ hsp.ne']
  have hEbound (u : Euc2) (hu : ‖u‖ < q) : ‖E u‖ < 1 := by
    rw [hE,norm_smul,Real.norm_of_nonneg (div_nonneg ha.le hsp.le)]
    rw [hf,radialShrink2DR,norm_smul]
    have hscale : 0 ≤ radialShrink2DScaleR (q/a) s (‖a⁻¹ • u‖^2) := by
      unfold radialShrink2DScaleR
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.le)
        (Real.smoothTransition.nonneg ((‖a⁻¹ • u‖^2-1)/((q/a)^2-1)))]
    rw [Real.norm_of_nonneg hscale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    have hsc : radialShrink2DScaleR (q/a) s (‖a⁻¹ • u‖^2) ≤ 1 := by
      unfold radialShrink2DScaleR
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.le)
        (sub_nonneg.mpr (Real.smoothTransition.le_one ((‖a⁻¹ • u‖^2-1)/((q/a)^2-1))))]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] at hsc
    calc
      a/s * (radialShrink2DScaleR (q/a) s ((a⁻¹ * ‖u‖)^2) * (a⁻¹ * ‖u‖)) ≤
          a/s * (1 * (a⁻¹ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc (mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg u))) (div_nonneg ha.le hsp.le)
      _ = ‖u‖/s := by field_simp [ha.ne',hsp.ne']
      _ < 1 := (div_lt_one hsp).mpr (hu.trans hqs)
  have hNormClosed (u : Euc2) : ‖E u‖ ≤ 1 ↔ ‖u‖ ≤ s := by
    by_cases hu : q ≤ ‖u‖
    · rw [hEouter _ hu,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hsp.le),inv_mul_le_iff₀ hsp,mul_one]
    · push Not at hu
      exact iff_of_true (hEbound u hu).le (hu.trans hqs).le
  have hNormOpen (u : Euc2) : ‖E u‖ < 1 ↔ ‖u‖ < s := by
    by_cases hu : q ≤ ‖u‖
    · rw [hEouter _ hu,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hsp.le),inv_mul_lt_iff₀ hsp,mul_one]
    · push Not at hu
      exact iff_of_true (hEbound u hu) (hu.trans hqs)
  refine ⟨e,b,hb,hEicd,hEcd,?_,heOuter,?_,?_⟩
  · intro u hu
    have h := hEinner u hu
    exact ⟨E.injective ((E.apply_symm_apply u).trans h.symm),h⟩
  · ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact mem_closedBall_zero_iff.mpr ((hNormClosed (e v)).mp (by
        change ‖E (E.symm v)‖ ≤ 1
        rw [E.apply_symm_apply]; exact mem_closedBall_zero_iff.mp hv))
    · intro hu
      exact ⟨E u,mem_closedBall_zero_iff.mpr ((hNormClosed u).mpr (mem_closedBall_zero_iff.mp hu)),E.symm_apply_apply u⟩
  · ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact mem_ball_zero_iff.mpr ((hNormOpen (e v)).mp (by
        change ‖E (E.symm v)‖ < 1
        rw [E.apply_symm_apply]; exact mem_ball_zero_iff.mp hv))
    · intro hu
      exact ⟨E u,mem_ball_zero_iff.mpr ((hNormOpen u).mpr (mem_ball_zero_iff.mp hu)),E.symm_apply_apply u⟩


section ActualRoot
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- The actual old normalized punctures are fixed pointwise by a
smooth global reparametrization, even though Q.diskReparam need not
preserve their radii. Its image of the disk is the literal inward cut. -/
theorem swarm_exists_root_cut_reparam
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1/4)
    (hnew : ∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1/2-2*δ) :
    ∃ H : Euc2 ≃ₜ Euc2,
      ContDiff ℝ ∞ (H : Euc2 → Euc2) ∧
      ContDiff ℝ ∞ (H.symm : Euc2 → Euc2) ∧
      (∀ u, ‖(Q.diskReparam k).symm u‖ ≤ 1/2-2*δ → H u = u ∧ H.symm u = u) ∧
      (∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
        ‖u-punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤ punctureRadius (G_W k).stage1.toThickened.genus →
          H u = u ∧ H.symm u = u) ∧
      (∀ u ∈ BoundaryS1, H u = Q.diskReparam k ((1/2-δ : ℝ) • u)) ∧
      H '' ClosedD2 = (Q.diskReparam k) '' closedBall 0 (1/2-δ) ∧
      H '' OpenD2 = (Q.diskReparam k) '' ball 0 (1/2-δ) := by
  let a := 1/2-2*δ
  let s := 1/2-δ
  have ha : 0 < a := by dsimp [a]; linarith
  have has : a < s := by dsimp [a,s]; linarith
  have hsl : s < 1 := by dsimp [s]; linarith
  obtain ⟨e,b,hb,hecd,heicd,hefix,heouter,heClosed,heOpen⟩ :=
    swarm_exists_radial_root_compression ha has hsl
  let d := Q.diskReparam k
  let H := d.symm.trans (e.trans d)
  have hH (u : Euc2) : H u = d (e (d.symm u)) := rfl
  have hHi (u : Euc2) : H.symm u = d (e.symm (d.symm u)) := rfl
  have hfix (u : Euc2) (hu : ‖d.symm u‖ ≤ a) : H u = u ∧ H.symm u = u := by
    rw [hH,hHi,(hefix _ hu).1,(hefix _ hu).2,d.apply_symm_apply]
    exact ⟨rfl,rfl⟩
  have hdC : d.symm '' ClosedD2 = ClosedD2 := by
    calc
      d.symm '' ClosedD2 = d.symm '' (d '' ClosedD2) := by
        rw [show d '' ClosedD2 = ClosedD2 from Q.diskReparam_closed k]
      _ = ClosedD2 := by rw [← image_comp]; simp
  have hdO : d.symm '' OpenD2 = OpenD2 := by
    have hd := d.image_interior ClosedD2
    have he : interior (d '' ClosedD2) = OpenD2 := by
      rw [show d '' ClosedD2 = ClosedD2 from Q.diskReparam_closed k]
      exact interior_closedBall _ (by norm_num)
    have hdO' : d '' OpenD2 = OpenD2 := by
      rw [he] at hd
      simpa [interior_closedBall] using hd
    calc
      d.symm '' OpenD2 = d.symm '' (d '' OpenD2) := by rw [hdO']
      _ = OpenD2 := by rw [← image_comp]; simp
  refine ⟨H,(Q.diskReparam_cd k).comp (hecd.comp (Q.diskReparam_inv_cd k)),
    (Q.diskReparam_cd k).comp (heicd.comp (Q.diskReparam_inv_cd k)),hfix,?_,?_,?_,?_⟩
  · intro j u hu
    apply hfix
    have h := hnew j (d.symm u) (by simpa [d] using hu)
    exact h.le
  · intro u hu
    have hdU : d.symm u = u := d.injective ((d.apply_symm_apply u).trans (Q.diskReparam_boundary k u hu).symm)
    rw [hH,hdU,heouter u (by rw [mem_sphere_zero_iff_norm.mp hu]; exact hb.le)]
  · change (d ∘ e ∘ d.symm) '' ClosedD2 = _
    rw [image_comp,image_comp,hdC,heClosed]
  · change (d ∘ e ∘ d.symm) '' OpenD2 = _
    rw [image_comp,image_comp,hdO,heOpen]

end ActualRoot

#print axioms swarm_exists_radial_root_compression
#print axioms swarm_exists_root_cut_reparam
end Poincare4DModern.Core
