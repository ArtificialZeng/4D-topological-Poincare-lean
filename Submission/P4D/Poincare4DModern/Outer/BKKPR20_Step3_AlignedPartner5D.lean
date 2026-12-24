import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OffsetReparam5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact offset straightening of the partner sphere: every small parallel
pushoff hits the attaching sphere at the same chosen south-pole parameter,
with no change to the unshifted core, and positive sphere orientation on
every offset fiber. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold RealInnerProductSpace

private lemma offDiskNormalCutoff_norm_lt_two (v : Euc 2) : ‖offDiskNormalCutoff v‖<2 := by
  by_cases hv : ‖v‖ < 2
  · unfold offDiskNormalCutoff
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    exact (mul_le_of_le_one_left (norm_nonneg v) (by linarith [Real.smoothTransition.nonneg (‖v‖^2-2)])).trans_lt hv
  · rw [offDiskNormalCutoff_eq_zero (le_of_not_gt hv),norm_zero];norm_num

private lemma reflectToSmooth {q : Euc 2→Euc 3} (hq : ContDiff ℝ ∞ q)
    (hqm : ∀ v, q v ∈ SphereS2) (hqn : ∀ v, q v ≠ northPoleS2.1) :
    ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => sphereReflectTo ⟨q p.2,hqm p.2⟩ p.1) := by
  let a : Euc 3 × Euc 2→Euc 3 := fun p=>q p.2-northPoleS2.1
  have ha : ContDiff ℝ ∞ a := (hq.comp contDiff_snd).sub contDiff_const
  have han (p : Euc 3 × Euc 2) : ‖a p‖^2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hqn p.2)))
  have he : (fun p : Euc 3 × Euc 2 => sphereReflectTo ⟨q p.2,hqm p.2⟩ p.1) =
      (fun p : Euc 3 × Euc 2 => p.1 - (2*inner ℝ p.1 (a p)/‖a p‖^2) • a p) := by
    funext p
    have hn : q p.2 ≠ Core.northPoleS2.1 := hqn p.2
    simp only [sphereReflectTo,hn,if_false,a]; rfl
  rw [he]
  exact contDiff_fst.sub (((contDiff_const.mul (contDiff_fst.inner ℝ ha)).div
    ((contDiff_norm_sq ℝ).comp ha) han).smul ha)

/-- Produce a smooth regular partner with all normal-offset poles lying on
the selected transverse sheet. Offset fibers are orientation-preservingly
reparametrized old fibers at normal scale `η`. The entire original core
and all local core maps remain exactly unchanged. -/
theorem exists_step3_offsetAlignedPartner_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (A : AnnularCInfFramedSphere M K₁) (G : AnnularCInfFramedSphere M K₂)
    (hG : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x,v)) ∘ annularSphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (x₀ : SphereS2)
    (hpt : A.core x₀=G.core southPoleS2)
    (htrans : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A x₀)
      (annularSphereLocalCoreMap4D G southPoleS2) (sphereLocalCoord4D x₀)
      (sphereLocalCoord4D southPoleS2) ≠ 0) :
    ∃ (η : ℝ) (G' : AnnularCInfFramedSphere M K₂),
      0<η ∧ η≤1 ∧ G'.core=G.core ∧
      (∀ x : SphereS2, annularSphereLocalCoreMap4D G' x=annularSphereLocalCoreMap4D G x) ∧
      Set.range G'.framing ⊆ Set.range G.framing ∧
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (x,v)) ∘ annularSphereLocalFramedMap4D G' x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1)))) ∧
      (∀ v : ClosedD2, G'.framing (southPoleS2,v) ∈ Set.range A.core) ∧
      (∀ v : Euc 2, ∃ Φ : SmoothS2Diffeo, ∀ w : Euc 3,
        G'.extMap (w,v)=G.extMap (Φ.toFun w,η • v)) := by
  obtain ⟨ρ,h,hρ,hρ1,hh,h0,hhits⟩ :=
    exists_step3_smooth_offset_hit_graph orient A G x₀ southPoleS2 hpt htrans
  have hsn : southPoleS2.1 ≠ northPoleS2.1 := by
    intro he
    have hc := congrArg (fun w : Euc 3=>w 2) he
    norm_num [southPoleS2,northPoleS2] at hc
  have hcont : ContinuousAt h 0 := (hh.contDiffAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hρ))).continuousAt
  have hev : ∀ᶠ v in 𝓝 (0:Euc 2), h v ≠ northPoleS2.1 :=
    hcont.eventually (isOpen_compl_singleton.mem_nhds (by rw [h0];exact hsn))
  obtain ⟨σ,hσ,hσavoid⟩ := Metric.mem_nhds_iff.mp hev
  let η := min ρ σ / 4
  have hη : 0<η := div_pos (lt_min hρ hσ) (by norm_num)
  have hη1 : η≤1 := by dsimp [η]; linarith [min_le_left ρ σ]
  let j : Euc 2→Euc 2 := fun v=>η • offDiskNormalCutoff v
  have hj : ContDiff ℝ ∞ j := contDiff_offDiskNormalCutoff.const_smul η
  have hj_norm (v : Euc 2) : ‖j v‖ < min ρ σ := by
    rw [show j v=η • offDiskNormalCutoff v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hη]
    have hb := offDiskNormalCutoff_norm_lt_two v
    dsimp [η] at hη ⊢
    nlinarith [mul_pos hη (sub_pos.mpr hb)]
  let q : Euc 2→Euc 3 := h ∘ j
  have hqρ (v : Euc 2) : j v∈Metric.ball 0 ρ :=
    mem_ball_zero_iff.mpr ((hj_norm v).trans_le (min_le_left _ _))
  have hqm (v : Euc 2) : q v ∈ SphereS2 := (hhits (j v) (hqρ v)).1
  have hqn (v : Euc 2) : q v ≠ northPoleS2.1 :=
    hσavoid (mem_ball_zero_iff.mpr ((hj_norm v).trans_le (min_le_right _ _)))
  have hq : ContDiff ℝ ∞ q := contDiffOn_univ.mp (hh.comp hj.contDiffOn
    (fun v _=>hqρ v))
  have hq0 : q 0=southPoleS2.1 := by
    change h (j 0)=southPoleS2.1
    have hj0 : j 0=0 := by unfold j offDiskNormalCutoff; simp
    rw [hj0,h0]
  let R : Euc 3 × Euc 2→Euc 3 := fun p=>sphereReflectTo ⟨q p.2,hqm p.2⟩ (sphereReflectTo southPoleS2 p.1)
  let I : Euc 3 × Euc 2→Euc 3 := fun p=>sphereReflectTo southPoleS2 (sphereReflectTo ⟨q p.2,hqm p.2⟩ p.1)
  have hrf := reflectToSmooth hq hqm hqn
  have hR : ContDiff ℝ ∞ R :=
    hrf.comp (((contDiff_sphereReflectTo southPoleS2).comp contDiff_fst).prodMk contDiff_snd)
  have hI : ContDiff ℝ ∞ I := (contDiff_sphereReflectTo southPoleS2).comp hrf
  have hRn (w : Euc 3) (v : Euc 2) : ‖R (w,v)‖=‖w‖ := by
    dsimp [R];rw [sphereReflectTo_norm,sphereReflectTo_norm]
  have hIn (w : Euc 3) (v : Euc 2) : ‖I (w,v)‖=‖w‖ := by
    dsimp [I];rw [sphereReflectTo_norm,sphereReflectTo_norm]
  have hInv (w : Euc 3) (v : Euc 2) : I (R (w,v),v)=w := by
    dsimp [R,I];rw [sphereReflectTo_involutive,sphereReflectTo_involutive]
  have hInv' (w : Euc 3) (v : Euc 2) : R (I (w,v),v)=w := by
    dsimp [R,I];rw [sphereReflectTo_involutive,sphereReflectTo_involutive]
  have hR0 (w : Euc 3) : R (w,0)=w := by
    have he : (⟨q 0,hqm 0⟩ : SphereS2)=southPoleS2 := Subtype.ext hq0
    dsimp only [R];rw [he,sphereReflectTo_involutive]
  have hRs (v : Euc 2) : R (southPoleS2.1,v)=q v := by
    dsimp only [R]
    rw [← sphereReflectTo_northPole southPoleS2,sphereReflectTo_involutive,
      sphereReflectTo_northPole]
  let G' := G.reparamFiberRotation R I hR hRn hInv η hη hη1
  refine ⟨η,G',hη,hη1,G.reparamFiberRotation_core R I hR hRn hInv η hη hη1 hR0,?_,
    G.reparamFiberRotation_range_subset R I hR hRn hInv η hη hη1,
    G.reparamFiberRotation_bijective_fderiv R I hR hI hRn hInv η hη hη1 hG,?_,?_⟩
  · intro x;funext u
    change G.extMap (R (sphereLocalParam4D x u,0),η • (0:Euc 2))=G.extMap (sphereLocalParam4D x u,0)
    rw [hR0,smul_zero]
  · intro v
    rw [←G'.extMap_eq]
    change G.extMap (R (southPoleS2.1,v.1),η • v.1)∈Set.range A.core
    rw [hRs]
    have hjv : j v.1=η • v.1 := by
      unfold j
      rw [offDiskNormalCutoff_eq_self (by nlinarith [mem_closedBall_zero_iff.mp v.2,norm_nonneg v.1])]
    change G.extMap (h (j v.1),η • v.1)∈Set.range A.core
    rw [←hjv]
    exact (hhits (j v.1) (hqρ v.1)).2
  · intro v
    let H : ℝ × Euc 3 → Euc 3 := fun p=>R (p.2,p.1 • v)
    let Hinv : ℝ × Euc 3 → Euc 3 := fun p=>I (p.2,p.1 • v)
    have hH : ContDiff ℝ ∞ H := hR.comp (contDiff_snd.prodMk (contDiff_fst.smul contDiff_const))
    have hHi : ContDiff ℝ ∞ Hinv := hI.comp (contDiff_snd.prodMk (contDiff_fst.smul contDiff_const))
    obtain ⟨Φ,hΦ,hinv⟩ := smoothS2Diffeo_of_isotopy H Hinv
      (fun w=>by dsimp [H];rw [zero_smul,hR0])
      (fun t w=>mem_sphere_zero_iff_norm.mpr ((hRn _ _).trans (mem_sphere_zero_iff_norm.mp w.2)))
      (fun t w=>mem_sphere_zero_iff_norm.mpr ((hIn _ _).trans (mem_sphere_zero_iff_norm.mp w.2)))
      (fun t w=>hInv _ _) (fun t w=>hInv' _ _)
      (fun _ _=>hH.contDiffAt) (fun _ _=>hHi.contDiffAt)
    refine ⟨Φ,fun w=>?_⟩
    change G.extMap (R (w,v),η • v)=G.extMap (Φ.toFun w,η • v)
    rw [hΦ]
    congr 1
    dsimp [H];rw [one_smul]

#print axioms exists_step3_offsetAlignedPartner_4d
end Poincare4DModern.Outer
