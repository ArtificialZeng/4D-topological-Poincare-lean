import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Global smooth normal-coordinate shrinking fixing every zero-normal
point and every attaching fiber, with strict normal thinning at all
open base points. This converts preservation of `handleInterior` into
preservation of the full open-base fibers. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

private def strictThinScale4D (u : Euc2) : ℝ := (1 + ‖u‖ ^ 2) / 2

private lemma strictThinScale4D_pos (u : Euc2) : 0 < strictThinScale4D u := by
  unfold strictThinScale4D
  positivity

private lemma strictThinScale4D_cd : ContDiff ℝ ∞ strictThinScale4D :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2

private def strictThinMap4D (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    strictThinScale4D (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)

private def strictThinInv4D (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    (strictThinScale4D (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)

private lemma strictThinMap4D_cd : ContDiff ℝ ∞ strictThinMap4D :=
  euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
    ((strictThinScale4D_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul
      (contDiff_snd.comp euc4ProdCLE.contDiff)))

private lemma strictThinInv4D_cd : ContDiff ℝ ∞ strictThinInv4D :=
  euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
    (((strictThinScale4D_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).inv
      (fun z => (strictThinScale4D_pos (euc4ToEuc2Prod z).1).ne')).smul
        (contDiff_snd.comp euc4ProdCLE.contDiff)))

private lemma strictThinMap4D_leftInv : Function.LeftInverse strictThinInv4D strictThinMap4D := by
  intro z
  unfold strictThinInv4D strictThinMap4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul,inv_mul_cancel₀ (strictThinScale4D_pos _).ne',one_smul,
    euc2ProdToEuc4_euc4ToEuc2Prod]

private lemma strictThinMap4D_bijective_fderiv (z : Euc4) :
    Function.Bijective (fderiv ℝ strictThinMap4D z) := by
  have hcomp : strictThinInv4D ∘ strictThinMap4D = id := funext strictThinMap4D_leftInv
  have hchain := fderiv_comp z (strictThinInv4D_cd.differentiable (by simp) _)
    (strictThinMap4D_cd.differentiable (by simp) _)
  rw [hcomp,fderiv_id] at hchain
  have hinj : Function.Injective (fderiv ℝ strictThinMap4D z) := by
    intro a b hab
    have h1 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f a) hchain
    have h2 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f b) hchain
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h1 h2
    exact h1.trans ((congrArg (fderiv ℝ strictThinInv4D (strictThinMap4D z)) hab).trans h2.symm)
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Strict normal thinning of any regular smooth framed disc, retaining
its entire original attaching region and exactly the global zero-sheet
map. Every open-base fiber now lies in the *old* handle interior, even
on the edge of the normal disk. -/
theorem CInfFramedDisc.exists_coreFixed_strictNormalThinning
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hDbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    ∃ D' : CInfFramedDisc b,
      range D'.framing ⊆ range D.framing ∧
      D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ D.framing '' handleInterior ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ p : attachingRegion, D'.framing p.1 = D.framing p.1) ∧
      discCoreMap4D D' = discCoreMap4D D ∧ (∀ u : ClosedD2, D'.core u = D.core u) := by
  let E := D.extMap ∘ strictThinMap4D
  have hE_cd : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E :=
    D.contMDiff_extMap.comp strictThinMap4D_cd.contMDiff
  have hc_le (u : ClosedD2) : strictThinScale4D u.1 ≤ 1 := by
    have h := mem_closedBall_zero_iff.mp u.2
    have hs : ‖(u : Euc2)‖ ^ 2 ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    unfold strictThinScale4D
    linarith
  have hc_lt (u : ClosedD2) (hu : (u : Euc2) ∈ OpenD2) : strictThinScale4D u.1 < 1 := by
    have h := mem_ball_zero_iff.mp hu
    have hs : ‖(u : Euc2)‖ ^ 2 < (1 : ℝ)^2 := pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
    unfold strictThinScale4D
    linarith
  let q : StandardHandle → StandardHandle := fun p =>
    (p.1,⟨strictThinScale4D p.1.1 • p.2.1,by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (strictThinScale4D_pos _)]
      calc strictThinScale4D p.1.1 * ‖(p.2 : Euc2)‖ ≤ 1 * ‖(p.2 : Euc2)‖ :=
          mul_le_mul_of_nonneg_right (hc_le p.1) (norm_nonneg _)
        _ ≤ 1 := by rw [one_mul]; exact mem_closedBall_zero_iff.mp p.2.2⟩)
  have hq_eq (p : StandardHandle) : strictThinMap4D (handleToEuc4 p) = handleToEuc4 (q p) := by
    unfold strictThinMap4D handleToEuc4 q
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hq_open (p : StandardHandle) (hp : (p.1 : Euc2) ∈ OpenD2) : q p ∈ handleInterior := by
    refine ⟨hp,?_⟩
    apply mem_ball_zero_iff.mpr
    change ‖strictThinScale4D p.1.1 • (p.2 : Euc2)‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (strictThinScale4D_pos _)]
    calc strictThinScale4D p.1.1 * ‖(p.2 : Euc2)‖ ≤ strictThinScale4D p.1.1 * 1 :=
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (strictThinScale4D_pos _).le
    _ < 1 := by rw [mul_one]; exact hc_lt p.1 hp
  have hq_bdy (p : attachingRegion) : q p.1 = p.1 := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      have hc : strictThinScale4D p.1.1.1 = 1 := by
        unfold strictThinScale4D
        rw [mem_sphere_zero_iff_norm.mp p.2]
        norm_num
      change strictThinScale4D p.1.1.1 • p.1.2.1 = p.1.2.1
      rw [hc,one_smul]
  have hEval (p : StandardHandle) : E (handleToEuc4 p) = D.framing (q p) := by
    change D.extMap (strictThinMap4D (handleToEuc4 p)) = _
    rw [hq_eq,D.extMap_eq]
  have hE_bdy (p : attachingRegion) : E (handleToEuc4 p.1) = b.map p := by
    rw [hEval,hq_bdy,D.agrees_boundary]
  have hE_disj : Disjoint (E '' (handleToEuc4 '' (univ : Set StandardHandle))) K := by
    apply D.disjoint_K.mono_left
    rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
    exact ⟨q p,(hEval p).symm⟩
  have hE_bij (p : StandardHandle) : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)) := by
    have hpoint : E (handleToEuc4 p) = D.extMap (handleToEuc4 (q p)) := by
      change D.extMap (strictThinMap4D (handleToEuc4 p)) = _
      rw [hq_eq]
    rw [hpoint]
    let c := chartAt Euc4 (D.extMap (handleToEuc4 (q p)))
    have hd : DifferentiableAt ℝ (c ∘ D.extMap) (handleToEuc4 (q p)) := by
      have hmax : c ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas hmax).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          D.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((c ∘ D.extMap) ∘ strictThinMap4D) (handleToEuc4 p))
    have hd' : DifferentiableAt ℝ (c ∘ D.extMap) (strictThinMap4D (handleToEuc4 p)) := by
      rw [hq_eq]; exact hd
    rw [fderiv_comp _ hd' (strictThinMap4D_cd.differentiable (by simp) _),hq_eq]
    exact (hDbij (q p)).comp (strictThinMap4D_bijective_fderiv _)
  let D' := cinfFramedDisc_of_global_immersion_4d b E hE_cd hE_bdy hE_disj
    (fun p => ⟨chartAt Euc4 (E (handleToEuc4 p)),IsManifold.chart_mem_maximalAtlas _,
      mem_chart_source Euc4 _,hE_bij p⟩)
  have hFr (p : StandardHandle) : D'.framing p = D.framing (q p) := hEval p
  have hCore : discCoreMap4D D' = discCoreMap4D D := by
    funext u
    change D.extMap (strictThinMap4D (euc2ProdToEuc4 (u,0))) = D.extMap (euc2ProdToEuc4 (u,0))
    unfold strictThinMap4D
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,smul_zero]
  refine ⟨D',?_,?_,hE_bij,?_,hCore,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨q p,(hFr p).symm⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨q p,hq_open p hp,(hFr p).symm⟩
  · intro p
    rw [hFr,hq_bdy]
  · intro u
    have h := congrFun hCore (u : Euc2)
    have h1 : discCoreMap4D D' u.1 = D'.core u := D'.extMap_eq (u,⟨0,mem_closedBall_self zero_le_one⟩)
    have h2 : discCoreMap4D D u.1 = D.core u := D.extMap_eq (u,⟨0,mem_closedBall_self zero_le_one⟩)
    rw [h1,h2] at h
    exact h

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.CInfFramedDisc.exists_coreFixed_strictNormalThinning
