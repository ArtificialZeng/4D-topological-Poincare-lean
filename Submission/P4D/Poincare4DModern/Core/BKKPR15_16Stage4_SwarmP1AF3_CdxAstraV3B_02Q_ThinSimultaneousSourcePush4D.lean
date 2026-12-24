import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1E_DomainLocalizedPushoff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Localize different pushes to disjoint source disks, including disks on a
self-intersecting cap. Compactness of each annulus of the original core supplies
a single smooth thinning of all required normal fibers. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Classical Manifold ContDiff

theorem cdxAstraV3B_source_push_of_core_annuli
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {n : ℕ}
    (c : Fin n → Euc 2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, ball (c i) (2 * a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (2 * a i)) (ball (c j) (2 * a j)))
    (S : Fin n → Set M) (Φ : Fin n → SmoothDiffeo4D M) (hClosed : ∀ i, IsClosed (S i))
    (hClean : ∀ i, Disjoint (S i) (K ∪ range b.map))
    (hFix : ∀ i x, x ∉ S i → Φ i x = x)
    (hAnn : ∀ i (x : ClosedD2), a i / 2 ≤ ‖x.1 - c i‖ → ‖x.1 - c i‖ ≤ a i →
      C.disc.core x ∉ S i) :
    ∃ D : SmoothCap4D b,
      (∀ i (x : ClosedD2), ‖x.1 - c i‖ < a i → D.disc.core x = Φ i (C.disc.core x)) ∧
      (∀ x : ClosedD2, (∀ i, a i ≤ ‖x.1 - c i‖) → D.disc.core x = C.disc.core x) ∧
      (∀ p : StandardHandle, (∀ i, 2 * a i ≤ ‖(p.1 : Euc 2) - c i‖) → D.disc.framing p = C.disc.framing p) ∧
      range D.disc.framing ⊆ range C.disc.framing ∪ ⋃ i, S i := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let ann (i : Fin n) := {x : ClosedD2 | a i / 2 ≤ ‖x.1 - c i‖ ∧ ‖x.1 - c i‖ ≤ a i}
  have hac (i : Fin n) : IsCompact (ann i) :=
    ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
      (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
  choose q hq hq1 hguard using (fun i => swarmW13_disc_tube_avoid_closed_on_closedD2
    C.disc (hac i) (hClosed i) (fun w hw => hAnn i w hw.1 hw.2))
  obtain ⟨T,scaleF,_,hScale,hScaleOut,hScaleIn,htext,hcore,hfr,hfrout,hbij⟩ :=
    swarmW13_thin_disc_in_balls C.disc C.bij_fderiv c (fun i => 2 * a i) (fun i => q i / 2)
      (fun i => mul_pos (by norm_num) (ha i)) hInt hSep (fun i => half_pos (hq i)) (fun i => by linarith [hq1 i])
  have ht (i : Fin n) : ball (c i) (a i) ⊆ ball (c i) (2 * a i) :=
    ball_subset_ball (by linarith [ha i])
  have hTann (i : Fin n) (u w : Euc 2) (h₁ : a i / 2 < ‖u - c i‖) (h₂ : ‖u - c i‖ < a i)
      (hw : ‖w‖ < 3 / 2) : T.extMap (euc2ProdToEuc4 (u,w)) ∉ S i := by
    have hu : u ∈ ClosedD2 := ball_subset_closedBall (hInt i (ht i (mem_ball.mpr (by simpa only [dist_eq_norm] using h₂))))
    have hqw : ‖(q i/2) • w‖ ≤ q i := by
      rw [norm_smul,Real.norm_of_nonneg (half_pos (hq i)).le]
      nlinarith only [mul_pos (hq i) (sub_pos.mpr hw), hq i]
    let p : StandardHandle := (⟨u,hu⟩,⟨(q i/2) • w,mem_closedBall_zero_iff.mpr (hqw.trans (hq1 i))⟩)
    have hfst : euc4FstCLM (euc2ProdToEuc4 (u,w)) = u := by ext k; fin_cases k <;> rfl
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (u,w)) = w := by ext k; fin_cases k <;> rfl
    rw [htext,hfst,hsnd,hScaleIn i u (by linarith)]
    change C.disc.extMap (handleToEuc4 p) ∉ S i
    rw [C.disc.extMap_eq]
    exact disjoint_left.mp (hguard i) ⟨p,⟨⟨h₁.le,h₂.le⟩,hqw⟩,rfl⟩
  have hfix (i : Fin n) (x : M) (hx : x ∉ S i) : Φ i x = x ∧ (Φ i).toHomeomorph.symm x = x :=
    ⟨hFix i x hx, (congrArg (Φ i).toHomeomorph.symm (hFix i x hx).symm).trans ((Φ i).toHomeomorph.symm_apply_apply x)⟩
  obtain ⟨D,hDi,hDo,hCi,hCo,hImg,hDreg⟩ := swarmW13_piecewise_diffeo_disc T hbij c a ha
    (fun i => (ht i).trans (hInt i)) (fun i j hij => (hSep hij).mono (ht i) (ht j))
    S Φ hClosed (fun i => (hClean i).mono_right subset_union_left) hfix hTann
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
  have hDopen : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (range b.map) := by
    rw [disjoint_left]; rintro _ ⟨p,hp,rfl⟩ hb
    by_cases hh : ∃ i, ‖(p.1 : Euc 2) - c i‖ < a i
    · obtain ⟨i,hi⟩ := hh
      rw [hDi i p hi] at hb
      have ho := disjoint_right.mp ((hClean i).mono_right subset_union_right) hb
      have hback := (hfix i _ ho).2
      rw [(Φ i).toHomeomorph.symm_apply_apply] at hback
      rw [← hback] at hb
      exact hTopen p hp hb
    · have out (i : Fin n) : a i ≤ ‖(p.1 : Euc 2) - c i‖ := le_of_not_gt (fun hi => hh ⟨i,hi⟩)
      exact hTopen p hp (by rwa [hDo p out] at hb)
  refine ⟨⟨D,hDreg,hDopen⟩, fun i x hx => (hCi i x hx).trans (by rw [hcore]),
    fun x hx => (hCo x hx).trans (by rw [hcore]), ?_, hImg.trans (union_subset_union_left _ hfr)⟩
  intro p hp
  exact (hDo p fun i => by linarith [hp i, ha i]).trans (hfrout p hp)

#print axioms cdxAstraV3B_source_push_of_core_annuli
end Poincare4DModern.Core
