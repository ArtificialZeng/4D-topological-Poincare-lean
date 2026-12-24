import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WholeBandWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TransverseTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyBoundaryCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite globally smooth probe charts for the genuine compact
Whitney lens. Any previously selected Whitney system can therefore be
included in a later relative generic filling without postulating a
global extension of its locally smooth normal map. -/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section SmoothProbe
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- A finite smooth probe cover of any compact parameter set in an
open domain. Each probe agrees on the unit disk with an affine
reparametrization of the given locally smooth surface. Every point
of the compact set has a probe parameter in the OPEN unit disk, so
the agreement holds in a neighborhood of that parameter. -/
theorem stage3_exists_smooth_probe_cover
    {f : Euc 2 → M} {U L : Set (Euc 2)}
    (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U)
    (hsm : ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ f U) :
    ∃ (N : ℕ) (c : Fin N → Euc 2) (rad : Fin N → ℝ) (surf : Fin N → Euc 2 → M),
      (∀ j, 0 < rad j) ∧
      (∀ j, ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (surf j)) ∧
      (∀ j, ∀ w ∈ Metric.closedBall (0 : Euc 2) 1, surf j w = f (c j + rad j • w)) ∧
      (∀ p ∈ L, ∃ (j : Fin N) (q : Euc 2), q ∈ Metric.ball (0 : Euc 2) 1 ∧
        c j + rad j • q = p) := by
  classical
  have hpt : ∀ p ∈ L, ∃ r > 0, Metric.ball p (2*r) ⊆ U := fun p hp => by
    obtain ⟨a,ha,hasub⟩ := Metric.isOpen_iff.mp hU p (hLU hp)
    exact ⟨a/2,half_pos ha,by simpa [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hasub⟩
  obtain ⟨t,htsub,htfin,htcov⟩ := hL.elim_finite_subcover_image
    (c := fun p : Euc 2 => if h : p ∈ L then Metric.ball p (hpt p h).choose else ∅)
    (fun p hp => by rw [dite_eq_left hp]; exact Metric.isOpen_ball)
    (fun p hp => Set.mem_iUnion₂.mpr ⟨p,hp,by rw [dite_eq_left hp]; exact Metric.mem_ball_self (hpt p hp).choose_spec.1⟩)
  let tf := htfin.toFinset
  let N := tf.card
  let e : Fin N ≃ tf := (Fintype.equivFinOfCardEq (Fintype.card_coe tf)).symm
  let c (j : Fin N) := (e j).1
  have hc (j : Fin N) : c j ∈ L := htsub (htfin.mem_toFinset.mp (e j).2)
  let rad (j : Fin N) := (hpt (c j) (hc j)).choose
  have hra (j : Fin N) : 0 < rad j := (hpt (c j) (hc j)).choose_spec.1
  have hrsub (j : Fin N) : Metric.ball (c j) (2*rad j) ⊆ U :=
    (hpt (c j) (hc j)).choose_spec.2
  let surf (j : Fin N) (q : Euc 2) := f (c j + rad j • smoothClamp2DUnit q)
  refine ⟨N,c,rad,surf,hra,?_,?_,?_⟩
  · intro j
    have haff : ContDiff ℝ ∞ (fun q : Euc 2 => c j + rad j • smoothClamp2DUnit q) :=
      contDiff_const.add (smoothClamp2DUnit_contDiff.const_smul (rad j))
    refine hsm.comp_contMDiff haff.contMDiff fun q => hrsub j ?_
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hra j)]
    nlinarith [smoothClamp2DUnit_norm_lt_two q,hra j]
  · intro j w hw
    change f (c j + rad j • smoothClamp2DUnit w) = f (c j + rad j • w)
    rw [smoothClamp2DUnit_eq_self (mem_closedBall_zero_iff.mp hw)]
  · intro p hp
    obtain ⟨z,hzt,hpz⟩ := Set.mem_iUnion₂.mp (htcov hp)
    rw [dite_eq_left (htsub hzt)] at hpz
    let j := e.symm ⟨z,htfin.mem_toFinset.mpr hzt⟩
    have hpj : p ∈ Metric.ball (c j) (rad j) := by simpa [c,rad,j] using hpz
    let q := (rad j)⁻¹ • (p-c j)
    have hq : q ∈ Metric.ball (0 : Euc 2) 1 := by
      rw [mem_ball_zero_iff]
      dsimp [q]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hra j))]
      have hlt := Metric.mem_ball.mp hpj
      rw [dist_eq_norm] at hlt
      rw [← div_eq_inv_mul,div_lt_iff₀ (hra j),one_mul]
      exact hlt
    refine ⟨j,q,hq,?_⟩
    dsimp [q]
    rw [smul_smul,mul_inv_cancel₀ (hra j).ne',one_smul]
    abel

/-- The local coordinate transform in every finite probe is regular. -/
theorem stage3_affine_probe_bijective (c : Euc 2) {rad : ℝ} (hrad : 0 < rad) (q : Euc 2) :
    Function.Bijective (fderiv ℝ (fun v : Euc 2 => c+rad • v) q) := by
  have hd : HasFDerivAt (fun v : Euc 2 => c+rad • v)
      (rad • ContinuousLinearMap.id ℝ (Euc 2)) q := by
    have h : HasFDerivAt (fun v : Euc 2 => c+rad • v)
        ((0 : Euc 2 →L[ℝ] Euc 2) + rad • ContinuousLinearMap.id ℝ (Euc 2)) q :=
      (hasFDerivAt_const c q).fun_add ((hasFDerivAt_id (𝕜 := ℝ) q).const_smul rad)
    simpa only [zero_add] using h
  rw [hd.fderiv]
  refine ⟨?_,?_⟩
  · intro x y he
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply] at he
    have h := congrArg (fun z : Euc 2 => rad⁻¹ • z) he
    simpa only [smul_smul,inv_mul_cancel₀ hrad.ne',one_smul] using h
  · intro x
    refine ⟨rad⁻¹ • x,?_⟩
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_smul,
      mul_inv_cancel₀ hrad.ne',one_smul]

variable {r : M → HalfLine} {δW : ControlRadius} {K_fill : Set M}
  {ρ : ℝ} {Φ : Euc4 → M}
  (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ Φ)

private lemma stage3_whitney_core_embed_contDiff :
    ContDiff ℝ ∞ (fun p : Euc 2 => (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4)) := by
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun j : Fin 4 =>
      (![(0:ℝ),p 0,p 1,0] : Fin 4 → ℝ) j) := by
    rw [contDiff_pi]; intro j; fin_cases j
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- Actual whole Whitney-core smoothness on an open neighborhood. -/
theorem FramedWhitneyDiscOnCollar4D.exists_open_smooth_core :
    ∃ U : Set (Euc 2), IsOpen U ∧ parabLens2D ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ W.wCore U := by
  let E (p : Euc 2) : Euc4 := WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]
  let U := E ⁻¹' Metric.thickening W.r_W parabLens4D
  have hE : ContDiff ℝ ∞ E := stage3_whitney_core_embed_contDiff
  refine ⟨U,Metric.isOpen_thickening.preimage hE.continuous,?_,?_⟩
  · intro p hp
    exact Metric.self_subset_thickening W.hrW_pos _ ⟨rfl,rfl,hp⟩
  · exact W.contMDiffOn_Ψ.comp hE.contMDiff.contMDiffOn (fun _ hp => hp)

/-- A finite family of globally smooth probe maps captures the whole
original Whitney core and transfers exact transversality of another
smooth surface from all probes to that core. -/
theorem FramedWhitneyDiscOnCollar4D.exists_finite_core_probes :
    ∃ (N : ℕ) (surf : Fin N → Euc 2 → M),
      (∀ j, ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (surf j)) ∧
      (∀ p ∈ parabLens2D, ∃ (j : Fin N) (q : Euc 2), q ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        surf j q = W.wCore p ∧
        ∀ (α : Euc 2 → M) (a : Euc 2),
          IsManifoldTransverseAt 4 α (surf j) a q → IsManifoldTransverseAt 4 α W.wCore a p) := by
  obtain ⟨U,hU,hLU,hsm⟩ := W.exists_open_smooth_core
  obtain ⟨N,c,rad,surf,hrad,hsurf,heq,hcov⟩ :=
    stage3_exists_smooth_probe_cover hU isCompact_parabLens2D hLU hsm
  refine ⟨N,surf,hsurf,?_⟩
  intro p hp
  obtain ⟨j,q,hq,hp_eq⟩ := hcov p hp
  refine ⟨j,q,Metric.ball_subset_closedBall hq,?_,?_⟩
  · rw [heq j q (Metric.ball_subset_closedBall hq),hp_eq]
  · intro α a htr
    have hev : surf j =ᶠ[𝓝 q] W.wCore ∘ (fun v => c j+rad j • v) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq)
        (fun v hv => heq j v (Metric.ball_subset_closedBall hv))
    have hcd : ContDiff ℝ ∞ (fun v : Euc 2 => c j+rad j • v) :=
      contDiff_const.add (contDiff_id.const_smul (rad j))
    exact stage3_transverse_transfer_right (h := fun v : Euc 2 => c j+rad j • v)
      (q := q) (q' := p) hp_eq (hcd.differentiable (by simp) q)
      (stage3_affine_probe_bijective (c j) (hrad j) q)
      (hsm.contMDiffAt (hU.mem_nhds (hLU hp))) hev htr

end SmoothProbe

section GuideBoundary
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

/-- Before constructing the interior, the actual normalized collar
already maps the model Whitney boundary into the exact chosen guide. -/
theorem Stage3MixedWhitneyArcs.collar_boundary_in_guide (k : D.κ)
    {b : Bool} {ρ : ℝ} {Φ : Euc4 → M}
    (hρ : 0 < ρ)
    (hF : ∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) :
    Φ '' parabLensBdry4D ⊆ D.image k := by
  rintro _ ⟨z,hz,rfl⟩
  have hs : z 1 ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp hz.2.2.1
  let u := Stage3MixedWhitneyArcs.stripClock (z 1) hs
  rcases hz with ⟨h0,h3,hsabs,hF0|hG0⟩
  · have heq : z = parabSheetF (WithLp.toLp 2 ![z 1,(0:ℝ)]) := by
      ext j; fin_cases j <;> simp [parabSheetF,h0,h3,hF0]
    rw [heq,hF (z 1) 0 (by linarith [hsabs]) (by rw [abs_zero]; exact div_pos hρ (by norm_num)),
      D.orientedDiscStripMap_on_arc,D.discStripMap_on_arc k (z 1) hs]
    exact Or.inl ⟨u,rfl⟩
  · have heq : z = parabSheetG (WithLp.toLp 2 ![(0:ℝ),z 1]) := by
      ext j; fin_cases j <;> simp [parabSheetG,h0,h3,hG0]
    rw [heq,hG 0 (z 1) (by linarith [hsabs]) (by rw [abs_zero]; exact div_pos hρ (by norm_num)),
      D.sphereStripMap_on_arc k (z 1) hs]
    exact Or.inr ⟨u,rfl⟩

end GuideBoundary

#print axioms FramedWhitneyDiscOnCollar4D.exists_finite_core_probes
#print axioms Stage3MixedWhitneyArcs.collar_boundary_in_guide

end Poincare4DModern.Core
