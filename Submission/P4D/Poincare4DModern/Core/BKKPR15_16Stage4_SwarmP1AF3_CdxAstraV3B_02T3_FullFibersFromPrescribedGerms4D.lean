import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Q_ThinSimultaneousSourcePush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Thicken finitely many prescribed cap germs to full source normal disks
by choosing the normal width separately at each base point. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Classical Manifold ContDiff

/-- Disjointly supported normal contractions put each full closed fiber of
a positive-radius patch inside its prescribed germ. -/
theorem cdxAstraV3B_full_fibers_of_prescribed_germs
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {n : ℕ}
    (c : Fin n → Euc 2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, ball (c i) (a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (a i)) (ball (c j) (a j)))
    (F : Fin n → Euc4 → M)
    (hG : ∀ i, (fun z => C.disc.extMap (euc2ProdToEuc4 (c i,0) + z)) =ᶠ[𝓝 0] F i) :
    ∃ (D : SmoothCap4D b) (d scale : Fin n → ℝ),
      (∀ i, 0 < d i ∧ d i ≤ a i / 2 ∧ 0 < scale i ∧ scale i ≤ 1) ∧
      D.disc.core = C.disc.core ∧ range D.disc.framing ⊆ range C.disc.framing ∧
      (∀ q : StandardHandle, (∀ i, a i ≤ ‖q.1.1 - c i‖) →
        D.disc.framing q = C.disc.framing q) ∧
      ∀ i (u v : Euc 2), ‖u‖ ≤ d i → ‖v‖ ≤ 1 →
        D.disc.extMap (euc2ProdToEuc4 (c i + u,v)) =
          F i (euc2ProdToEuc4 (u,scale i • v)) := by
  have hzero : euc2ProdToEuc4 (0 : Euc 2 × Euc 2) = 0 := by
    ext i; fin_cases i <;> rfl
  have hTend : Tendsto euc2ProdToEuc4 (𝓝 (0:Euc 2 × Euc 2)) (𝓝 0) := by
    simpa only [hzero] using (contDiff_euc2ProdToEuc4.continuous.continuousAt
      (x := (0:Euc 2 × Euc 2))).tendsto
  choose t ht hEq using fun i => Metric.mem_nhds_iff.mp ((hG i).comp_tendsto hTend)
  let d (i : Fin n) := min (a i / 2) (t i / 2)
  let scale (i : Fin n) := min 1 (t i / 2)
  have hscale i : 0 < scale i := lt_min zero_lt_one (half_pos (ht i))
  have hle i : scale i ≤ 1 := min_le_left _ _
  obtain ⟨T,scaleF,_,hScale,_,hScaleIn,htext,hcore,hfr,hfrout,hbij⟩ :=
    swarmW13_thin_disc_in_balls C.disc C.bij_fderiv c a scale ha hInt hSep hscale hle
  have hTopen (p : StandardHandle) (hp : (p.1 : Euc 2) ∈ OpenD2) : T.framing p ∉ range b.map := by
    let u := (p.1 : Euc 2)
    let v := (p.2 : Euc 2)
    have hv : ‖scaleF u • v‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (hScale u).1.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hScale u).1.le).trans (by simpa using (hScale u).2)
    let p' : StandardHandle := (p.1,⟨scaleF u • v,mem_closedBall_zero_iff.mpr hv⟩)
    have heq : T.framing p = C.disc.framing p' := by
      have h₁ : euc4FstCLM (handleToEuc4 p) = u := by ext k; fin_cases k <;> rfl
      have h₂ : euc4SndCLM (handleToEuc4 p) = v := by ext k; fin_cases k <;> rfl
      rw [← T.extMap_eq, htext, ← C.disc.extMap_eq, h₁, h₂]
      rfl
    rw [heq]
    exact disjoint_left.mp C.open_disj_bdy ⟨p', hp, rfl⟩
  let D : SmoothCap4D b := ⟨T,hbij,disjoint_left.mpr (by
    rintro _ ⟨p,hp,rfl⟩
    exact hTopen p hp)⟩
  refine ⟨D,d,scale,fun i => ⟨lt_min (half_pos (ha i)) (half_pos (ht i)),
    min_le_left _ _, hscale i, hle i⟩,hcore,hfr,hfrout,?_⟩
  intro i u v hu hv
  have huv : (u,scale i • v) ∈ ball (0:Euc 2 × Euc 2) (t i) := by
    apply mem_ball_zero_iff.mpr
    rw [Prod.norm_def]
    apply max_lt
    · exact (hu.trans (min_le_right _ _)).trans_lt (half_lt_self (ht i))
    · rw [norm_smul,Real.norm_of_nonneg (hscale i).le]
      calc
        scale i * ‖v‖ ≤ scale i * 1 := mul_le_mul_of_nonneg_left hv (hscale i).le
        _ ≤ t i / 2 := by rw [mul_one]; exact min_le_right _ _
        _ < t i := half_lt_self (ht i)
  have hg := hEq i huv
  have hadd : euc2ProdToEuc4 (c i,0) + euc2ProdToEuc4 (u,scale i • v) =
      euc2ProdToEuc4 (c i + u,scale i • v) := by
    ext j; fin_cases j <;> simp [euc2ProdToEuc4]
  change C.disc.extMap _ = F i _ at hg
  rw [hadd] at hg
  change T.extMap _ = _
  rw [htext]
  have hf : euc4FstCLM (euc2ProdToEuc4 (c i + u,v)) = c i + u := by
    ext j; fin_cases j <;> rfl
  have hs : euc4SndCLM (euc2ProdToEuc4 (c i + u,v)) = v := by ext j; fin_cases j <;> rfl
  rw [hf,hs,hScaleIn i (c i + u) (by simpa only [add_sub_cancel_left] using hu.trans (min_le_left _ _))]
  exact hg

/-- Finite-index form for selecting radii directly on labeled source sites. -/
theorem cdxAstraV3B_finite_full_fibers_of_prescribed_germs
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {I : Type*} [Finite I]
    (c : I → Euc 2) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, ball (c i) (a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (a i)) (ball (c j) (a j)))
    (F : I → Euc4 → M)
    (hG : ∀ i, (fun z => C.disc.extMap (euc2ProdToEuc4 (c i,0) + z)) =ᶠ[𝓝 0] F i) :
    ∃ (D : SmoothCap4D b) (d scale : I → ℝ),
      (∀ i, 0 < d i ∧ d i ≤ a i / 2 ∧ 0 < scale i ∧ scale i ≤ 1) ∧
      D.disc.core = C.disc.core ∧ range D.disc.framing ⊆ range C.disc.framing ∧
      (∀ q : StandardHandle, (∀ i, a i ≤ ‖q.1.1 - c i‖) →
        D.disc.framing q = C.disc.framing q) ∧
      ∀ i (u v : Euc 2), ‖u‖ ≤ d i → ‖v‖ ≤ 1 →
        D.disc.extMap (euc2ProdToEuc4 (c i + u,v)) =
          F i (euc2ProdToEuc4 (u,scale i • v)) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let e := Fintype.equivFin I
  obtain ⟨D,d,sc,hd,hcore,hR,hOut,hIn⟩ :=
    cdxAstraV3B_full_fibers_of_prescribed_germs C (c ∘ e.symm) (a ∘ e.symm)
      (fun i => ha _) (fun i => hInt _) (fun i j hij => hSep (e.symm.injective.ne hij))
      (F ∘ e.symm) (fun i => hG _)
  refine ⟨D, d ∘ e, sc ∘ e, fun i => ?_,hcore,hR,?_,?_⟩
  · simpa [Function.comp_def] using hd (e i)
  · intro q h
    exact hOut q (fun i => h (e.symm i))
  · intro i u v hu hv
    simpa [Function.comp_def] using hIn (e i) u v hu hv

#print axioms cdxAstraV3B_finite_full_fibers_of_prescribed_germs
#print axioms cdxAstraV3B_full_fibers_of_prescribed_germs
end Poincare4DModern.Core
