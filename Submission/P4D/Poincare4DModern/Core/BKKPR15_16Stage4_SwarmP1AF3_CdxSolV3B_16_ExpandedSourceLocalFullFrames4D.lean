import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Q_ThinSimultaneousSourcePush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_14_FullDockGermExpansion4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Source-local supported pushes with an explicit full framed-disc identity, and
full-size target dock enlargement from a compatible small chart germ. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Classical Manifold ContDiff

/-- The full-frame strengthened version of the simultaneous core-annulus push.
The positive normal width is bounded by an arbitrary requested limit and is
literal in the pointwise formula over every closed normal disc. -/
theorem cdxSolV3B_source_local_fullFrame_push
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {n : ℕ}
    (c : Fin n → Euc 2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, ball (c i) (2 * a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (2 * a i)) (ball (c j) (2 * a j)))
    (S : Fin n → Set M) (Φ : Fin n → SmoothDiffeo4D M) (hClosed : ∀ i, IsClosed (S i))
    (hClean : ∀ i, Disjoint (S i) (K ∪ range b.map))
    (hFix : ∀ i x, x ∉ S i → Φ i x = x)
    (hAnn : ∀ i (x : ClosedD2), a i / 2 ≤ ‖x.1 - c i‖ → ‖x.1 - c i‖ ≤ a i →
      C.disc.core x ∉ S i)
    (limit : Fin n → ℝ) (hlim : ∀ i, 0 < limit i) :
    ∃ (D : SmoothCap4D b) (ρ : Fin n → ℝ),
      (∀ i, 0 < ρ i ∧ ρ i ≤ 1 ∧ ρ i ≤ limit i) ∧
      (∀ i (p : StandardHandle), ‖p.1.1 - c i‖ < a i →
        D.disc.framing p = Φ i (C.disc.extMap
          (euc2ProdToEuc4 (p.1.1,ρ i • p.2.1)))) ∧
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
  let ρ (i : Fin n) := min (q i / 2) (limit i)
  have hρ (i : Fin n) : 0 < ρ i := lt_min (half_pos (hq i)) (hlim i)
  have hρq (i : Fin n) : ρ i ≤ q i / 2 := min_le_left _ _
  have hρ1 (i : Fin n) : ρ i ≤ 1 := (hρq i).trans (by linarith [hq1 i])
  obtain ⟨T,scaleF,_,hScale,_hScaleOut,hScaleIn,htext,hcore,hfr,hfrout,hbij⟩ :=
    swarmW13_thin_disc_in_balls C.disc C.bij_fderiv c (fun i => 2 * a i) ρ
      (fun i => mul_pos (by norm_num) (ha i)) hInt hSep hρ hρ1
  have ht (i : Fin n) : ball (c i) (a i) ⊆ ball (c i) (2 * a i) :=
    ball_subset_ball (by linarith [ha i])
  have hTann (i : Fin n) (u w : Euc 2) (h₁ : a i / 2 < ‖u - c i‖) (h₂ : ‖u - c i‖ < a i)
      (hw : ‖w‖ < 3 / 2) : T.extMap (euc2ProdToEuc4 (u,w)) ∉ S i := by
    have hu : u ∈ ClosedD2 := ball_subset_closedBall (hInt i (ht i (mem_ball.mpr (by simpa only [dist_eq_norm] using h₂))))
    have hqw : ‖ρ i • w‖ ≤ q i := by
      rw [norm_smul,Real.norm_of_nonneg (hρ i).le]
      calc
        ρ i * ‖w‖ ≤ ρ i * (3/2) := mul_le_mul_of_nonneg_left hw.le (hρ i).le
        _ ≤ (q i/2)*(3/2) := mul_le_mul_of_nonneg_right (hρq i) (by norm_num)
        _ ≤ q i := by linarith [hq i]
    let p : StandardHandle := (⟨u,hu⟩,⟨ρ i • w,mem_closedBall_zero_iff.mpr (hqw.trans (hq1 i))⟩)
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
  refine ⟨⟨D,hDreg,hDopen⟩,ρ,fun i => ⟨hρ i,hρ1 i,min_le_right _ _⟩,?_,
    fun i x hx => (hCi i x hx).trans (by rw [hcore]),
    fun x hx => (hCo x hx).trans (by rw [hcore]), ?_, hImg.trans (union_subset_union_left _ hfr)⟩
  · intro i p hp
    change D.framing p = _
    rw [hDi i p hp,← T.extMap_eq,htext]
    have hf : euc4FstCLM (handleToEuc4 p) = p.1.1 := by ext j; fin_cases j <;> rfl
    have hs : euc4SndCLM (handleToEuc4 p) = p.2.1 := by ext j; fin_cases j <;> rfl
    rw [hf,hs,hScaleIn i _ (by linarith)]
  · intro p hp
    exact (hDo p fun i => by linarith [hp i, ha i]).trans (hfrout p hp)

/-- Realize a whole prescribed normalized dock patch from an arbitrarily
small exact source germ. This uses source-local replacement, not one ambient
diffeomorphism applied to both preimages of an actual self-hit. The only
seam guard needed here is on each original compact core annulus. -/
theorem cdxSolV3B_expand_sourceLocal_framed_germs
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {n : ℕ}
    (c : Fin n → Euc2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, ball (c i) (2*a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (2*a i)) (ball (c j) (2*a j)))
    (U : Fin n → Set Euc4) (F : Fin n → Euc4 → M)
    (hU : ∀ i, IsOpen (U i))
    (hcd : ∀ i, ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F i) (U i))
    (hbij : ∀ i z, z ∈ U i → Bijective (fderiv ℝ (chartAt Euc4 (F i z) ∘ F i) z))
    (hinj : ∀ i, InjOn (F i) (U i))
    (r R rb rn : Fin n → ℝ)
    (hrb : ∀ i, 0 < rb i) (hrn : ∀ i, 0 < rn i)
    (hrfit : ∀ i, rb i + rn i ≤ r i) (hrR : ∀ i, r i < R i)
    (hRoom : ∀ i, closedBall (0:Euc4) (R i) ⊆ U i)
    (hClean : ∀ i, Disjoint (F i '' closedBall (0:Euc4) (R i)) (K ∪ range b.map))
    (hAnn : ∀ i (x : ClosedD2), a i/2 ≤ ‖x.1-c i‖ → ‖x.1-c i‖ ≤ a i →
      C.disc.core x ∉ F i '' closedBall (0:Euc4) (R i))
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (hGerm : ∀ i z, z ∈ ball (0:Euc4) (d i) →
      C.disc.extMap (euc2ProdToEuc4 (c i,0) + z) = F i z) :
    ∃ (D : SmoothCap4D b) (k scale : Fin n → ℝ),
      (∀ i, 0 < k i ∧ k i ≤ 1 ∧ 0 < scale i ∧ scale i ≤ rn i ∧ k i * rb i < a i / 2) ∧
      (∀ i (u : Euc2) (v : ClosedD2), ‖u‖ ≤ rb i →
        D.disc.extMap (euc2ProdToEuc4 (c i+k i • u,v.1)) = F i (euc2ProdToEuc4 (u,scale i • v.1))) ∧
      (∀ p : StandardHandle, (∀ i, 2*a i ≤ ‖p.1.1-c i‖) → D.disc.framing p = C.disc.framing p) ∧
      range D.disc.framing ⊆ range C.disc.framing ∪ ⋃ i, F i '' closedBall (0:Euc4) (R i) := by
  classical
  have hr (i) : 0 < r i := by linarith [hrb i,hrn i,hrfit i]
  let ε (i : Fin n) := min (d i) (a i/2)
  have hε (i) : 0 < ε i := lt_min (hd i) (half_pos (ha i))
  choose k Φ hk hk1 hsmall hExact hFix _hMap using fun i =>
    cdxSolV3B_expand_regular_dock (hU i) (hcd i) (hbij i) (hinj i)
      (hr i) (hrR i) (hε i) (hRoom i)
  let S (i : Fin n) := F i '' closedBall (0:Euc4) (R i)
  have hCl (i) : IsClosed (S i) :=
    ((isCompact_closedBall (0:Euc4) (R i)).image_of_continuousOn ((hcd i).continuousOn.mono (hRoom i))).isClosed
  have hFix' (i) (x : M) (hx : x ∉ S i) : Φ i x = x :=
    hFix i x fun h => hx (image_mono ball_subset_closedBall h)
  obtain ⟨D,ρ,hρ,hFrame,_hCore,_hCoreOut,hOut,hRange⟩ :=
    cdxSolV3B_source_local_fullFrame_push C c a ha hInt hSep S Φ hCl hClean hFix' hAnn
      (fun i => k i*rn i) (fun i => mul_pos (hk i) (hrn i))
  let scale (i : Fin n) := ρ i/k i
  have hscale (i) : 0 < scale i := div_pos (hρ i).1 (hk i)
  have hscalele (i) : scale i ≤ rn i := (div_le_iff₀ (hk i)).mpr (by
    simpa only [mul_comm] using (hρ i).2.2)
  have hkr (i) : k i*rb i < a i/2 := by
    have hb : rb i ≤ r i := by linarith [hrfit i,hrn i]
    exact (mul_le_mul_of_nonneg_left hb (hk i).le).trans_lt
      ((hsmall i).trans_le (min_le_right _ _))
  refine ⟨D,k,scale,fun i => ⟨hk i,hk1 i,hscale i,hscalele i,hkr i⟩,?_,hOut,hRange⟩
  intro i u v hu
  let z := euc2ProdToEuc4 (u,scale i • v.1)
  have hz : ‖z‖ ≤ r i := by
    have h := norm_euc2ProdToEuc4_sub_le u (scale i • v.1) 0 0
    have hzero : euc2ProdToEuc4 ((0:Euc2),0) = 0 := by ext j; fin_cases j <;> rfl
    rw [hzero,sub_zero,sub_zero,sub_zero] at h
    have hv : ‖scale i • v.1‖ ≤ rn i := by
      rw [norm_smul,Real.norm_of_nonneg (hscale i).le]
      exact (mul_le_of_le_one_right (hscale i).le (mem_closedBall_zero_iff.mp v.2)).trans (hscalele i)
    exact h.trans ((add_le_add hu hv).trans (hrfit i))
  have hzk : k i • z ∈ ball (0:Euc4) (d i) := by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg (hk i).le]
    exact (mul_le_mul_of_nonneg_left hz (hk i).le).trans_lt
      ((hsmall i).trans_le (min_le_left _ _))
  have hsource : ‖c i+k i • u-c i‖ < a i := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hk i).le]
    exact (mul_le_mul_of_nonneg_left hu (hk i).le).trans_lt
      ((hkr i).trans (half_lt_self (ha i)))
  let q : StandardHandle := (⟨c i+k i • u,ball_subset_closedBall (hInt i
    (mem_ball.mpr (by rw [dist_eq_norm]; linarith [ha i])))⟩,v)
  have hcoord : euc2ProdToEuc4 (c i+k i • u,ρ i • v.1) =
      euc2ProdToEuc4 (c i,0) + k i • z := by
    have hmul : k i * scale i = ρ i := by dsimp [scale]; field_simp [(hk i).ne']
    ext j
    fin_cases j <;> simp [z,euc2ProdToEuc4,smul_eq_mul,← mul_assoc,hmul]
  change D.disc.extMap (handleToEuc4 q) = F i z
  rw [D.disc.extMap_eq,hFrame i q hsource]
  change Φ i (C.disc.extMap (euc2ProdToEuc4 (c i+k i • u,ρ i • v.1))) = _
  rw [hcoord,hGerm i _ hzk]
  exact hExact i z (mem_closedBall_zero_iff.mpr hz)

#print axioms cdxSolV3B_source_local_fullFrame_push
#print axioms cdxSolV3B_expand_sourceLocal_framed_germs
end Poincare4DModern.Core
