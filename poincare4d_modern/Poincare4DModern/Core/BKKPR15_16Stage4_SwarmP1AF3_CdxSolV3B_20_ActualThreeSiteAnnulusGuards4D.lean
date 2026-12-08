import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Z2_ActualWallAndDonorFramedDisks4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_15_FullWallSegmentStaticRooms4D

/-! The central enlargement can be applied on disjoint source disks of
each actual branch. The annulus [s/4,s/2] is literally unmodified by
all three-site transfers. Full donor pole fibers lie outside the new
thinning supports, and retained preimages on a self-hit stay fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {I : Type} {K : Set M} {bd : I → FramedDiskBoundary M K}
  {C₀ : ∀ i, SmoothCap4D (bd i)} {o : SmoothOrientation4D M}
  {Z : Set M} {Zcore : I → Set M} {G : Extra05EGenericCapFamily bd C₀ o Z Zcore}
  (Sel : Extra05EPunctureSelection G)

/-- Simultaneous parent radii for every actual selected preimage. No
global finiteness assumption is used. -/
theorem cdxSolV3B_actual_parent_reserve :
    ∃ cut : S2BPuncIdx Sel → ℝ, (∀ p, 0 < cut p) ∧
      (∀ p, closedBall p.2.1.1 (2*cut p) ⊆ ball (0:Euc2) (G.r_col p.1)) ∧
      (∀ x : I, Pairwise fun u v : Sel.P x =>
        Disjoint (closedBall u.1.1 (2*cut ⟨x,u⟩)) (closedBall v.1.1 (2*cut ⟨x,v⟩))) ∧
      ∀ (p q : S2BPuncIdx Sel), (Sel.partner q.1 q.2).1 = p.1 →
        (Sel.partner q.1 q.2).2.1 ∉ closedBall p.2.1.1 (2*cut p) := by
  classical
  have h (x : I) := swMultiGlue_actual_branch_crossing_balls Sel x
    (lam := 1) (R_lim := G.r_col x) zero_lt_one (by simp) (fun _ => 1) (fun _ => zero_lt_one)
  choose n idx t ht hSub hDis hRet using h
  let cut (p : S2BPuncIdx Sel) := t p.1 ((idx p.1).symm p.2)
  refine ⟨cut,fun p => (ht _ _).1,?_,?_,?_⟩
  · rintro ⟨x,u⟩
    simpa only [cut,Equiv.apply_symm_apply,one_smul] using hSub x ((idx x).symm u)
  · intro x u v hne
    have h : (idx x).symm u ≠ (idx x).symm v := (idx x).symm.injective.ne hne
    simpa only [cut,Equiv.apply_symm_apply,one_smul] using hDis x h
  · rintro ⟨x,u⟩ ⟨y,v⟩ h
    simpa only [cut,Equiv.apply_symm_apply,one_smul] using hRet x ((idx x).symm u) y v h

private def yAxis : Euc2 := WithLp.toLp 2 ![0,1]
private lemma norm_yAxis : ‖yAxis‖ = 1 := by
  have hs : ‖yAxis‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [yAxis,Real.norm_eq_abs]
  nlinarith [norm_nonneg yAxis]

/-- After the actual three-site moves, the whole central annulus
[s/4,s/2] is unchanged, also with respect to all other crossing sites.
A closed dock avoiding original cores is therefore a valid support for
a new central full-frame stretch. -/
theorem cdxSolV3B_actual_threeSite_central_annulusGuard
    (cut s : S2BPuncIdx Sel → ℝ)
    (hcut : ∀ p, 0 < cut p)
    (hs : ∀ p, 0 < s p ∧ s p < cut p)
    (hSub : ∀ p, closedBall p.2.1.1 (2*cut p) ⊆ ball (0:Euc2) (G.r_col p.1))
    (hDis : ∀ x : I, Pairwise fun u v : Sel.P x =>
      Disjoint (closedBall u.1.1 (2*cut ⟨x,u⟩)) (closedBall v.1.1 (2*cut ⟨x,v⟩)))
    (hRet : ∀ (p q : S2BPuncIdx Sel), (Sel.partner q.1 q.2).1 = p.1 →
      (Sel.partner q.1 q.2).2.1 ∉ closedBall p.2.1.1 (2*cut p))
    (w : S2BPuncIdx Sel → Option Bool → ClosedD2)
    (hw : ∀ p, w p none = p.2.1 ∧
      (w p (some true)).1 = p.2.1.1 + s p • yAxis ∧
      (w p (some false)).1 = p.2.1.1 - s p • yAxis)
    (B : ∀ x, SmoothCap4D (bd x))
    (hFix : ∀ x (q : StandardHandle),
      (∀ (u : Sel.P x) b, s ⟨x,u⟩ / 4 ≤ ‖q.1.1 - (w ⟨x,u⟩ b).1‖) →
      (B x).disc.framing q = (G.C x).disc.framing q)
    (S : S2BPuncIdx Sel → Set M)
    (hS : ∀ p, Disjoint (S p) (⋃ x, range (G.C x).disc.core)) :
    (∀ p, ball p.2.1.1 (s p) ⊆ OpenD2) ∧
    (∀ x : I, Pairwise fun u v : Sel.P x =>
      Disjoint (ball u.1.1 (s ⟨x,u⟩)) (ball v.1.1 (s ⟨x,v⟩))) ∧
    (∀ (p : S2BPuncIdx Sel) (u : ClosedD2), s p/4 ≤ ‖u.1-p.2.1.1‖ →
      ‖u.1-p.2.1.1‖ ≤ s p/2 → (B p.1).disc.core u ∉ S p) ∧
    (∀ (p q : S2BPuncIdx Sel), (Sel.partner q.1 q.2).1 = p.1 →
      s p ≤ ‖(Sel.partner q.1 q.2).2.1-p.2.1.1‖) ∧
    (∀ (p : S2BPuncIdx Sel) (q : StandardHandle), G.r_col p.1 ≤ ‖q.1.1‖ →
      s p ≤ ‖q.1.1-p.2.1.1‖) ∧
    ∀ (p q : S2BPuncIdx Sel) b, p.1 = q.1 →
      s p ≤ ‖(w q (some b)).1-p.2.1.1‖ := by
  have hbig (p : S2BPuncIdx Sel) : s p ≤ 2*cut p := by linarith [hcut p,(hs p).2]
  have bsub (p : S2BPuncIdx Sel) : ball p.2.1.1 (s p) ⊆ closedBall p.2.1.1 (2*cut p) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (hbig p))
  have hsite (p : S2BPuncIdx Sel) (t : Option Bool) : ‖(w p t).1-p.2.1.1‖ ≤ s p := by
    cases t with
    | none =>
      rw [(hw p).1,sub_self,norm_zero]; exact (hs p).1.le
    | some b =>
      cases b
      · rw [(hw p).2.2,show p.2.1.1-s p • yAxis-p.2.1.1 = -(s p • yAxis) by abel,
          norm_neg,norm_smul,Real.norm_of_nonneg (hs p).1.le,norm_yAxis,mul_one]
      · rw [(hw p).2.1,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hs p).1.le,norm_yAxis,mul_one]
  have hflank (p : S2BPuncIdx Sel) (b : Bool) : ‖(w p (some b)).1-p.2.1.1‖ = s p := by
    cases b
    · rw [(hw p).2.2,show p.2.1.1-s p • yAxis-p.2.1.1 = -(s p • yAxis) by abel,
        norm_neg,norm_smul,Real.norm_of_nonneg (hs p).1.le,norm_yAxis,mul_one]
    · rw [(hw p).2.1,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hs p).1.le,norm_yAxis,mul_one]
  refine ⟨fun p => (bsub p).trans ((hSub p).trans (ball_subset_ball (G.hr_col p.1).2.le)),
    fun x u v h => (hDis x h).mono (bsub ⟨x,u⟩) (bsub ⟨x,v⟩),?_,?_,?_,?_⟩
  · rintro ⟨x,u⟩ z hlo hhi hz
    let p : S2BPuncIdx Sel := ⟨x,u⟩
    let q : StandardHandle := (z,⟨0,mem_closedBall_self zero_le_one⟩)
    have he : (B x).disc.core z = (G.C x).disc.core z := by
      apply hFix x q
      intro v b
      let p' : S2BPuncIdx Sel := ⟨x,v⟩
      by_cases huv : u = v
      · subst v
        cases b with
        | none => simpa only [(hw p).1] using hlo
        | some b =>
          change s p/4 ≤ ‖z.1-(w p (some b)).1‖
          have htri := norm_sub_le_norm_sub_add_norm_sub (w p (some b)).1 z.1 p.2.1.1
          rw [hflank,norm_sub_rev (w p (some b)).1 z.1] at htri
          linarith [(hs p).1]
      · change s p'/4 ≤ ‖z.1-(w p' b).1‖
        by_contra! hnear
        have hzp' : z.1 ∈ closedBall p'.2.1.1 (2*cut p') := by
          apply mem_closedBall_iff_norm.mpr
          have htri := norm_sub_le_norm_sub_add_norm_sub z.1 (w p' b).1 p'.2.1.1
          linarith [hsite p' b,(hs p').2,hcut p']
        have hzp : z.1 ∈ closedBall p.2.1.1 (2*cut p) :=
          mem_closedBall_iff_norm.mpr (hhi.trans (by linarith [hbig p,(hs p).1]))
        exact disjoint_left.mp (hDis x huv) hzp hzp'
    exact disjoint_left.mp (hS p) hz (mem_iUnion.mpr ⟨x,z,he.symm⟩)
  · intro p q h
    apply (hbig p).trans
    exact le_of_not_gt (fun hv => hRet p q h (mem_closedBall_iff_norm.mpr hv.le))
  · intro p q h
    apply (hbig p).trans
    exact le_of_not_gt (fun hv => (not_lt_of_ge h) (mem_ball_zero_iff.mp
      (hSub p (mem_closedBall_iff_norm.mpr hv.le))))
  · rintro ⟨x,u⟩ ⟨y,v⟩ b h
    change x = y at h
    subst y
    let p : S2BPuncIdx Sel := ⟨x,u⟩
    let q : S2BPuncIdx Sel := ⟨x,v⟩
    by_cases huv : u = v
    · subst v
      exact (hflank p b).ge
    · by_contra! hh
      have hp : (w q (some b)).1 ∈ closedBall p.2.1.1 (2*cut p) :=
        mem_closedBall_iff_norm.mpr (hh.le.trans (hbig p))
      have hq : (w q (some b)).1 ∈ closedBall q.2.1.1 (2*cut q) :=
        mem_closedBall_iff_norm.mpr ((hsite q (some b)).trans (hbig q))
      exact disjoint_left.mp (hDis x huv) hp hq

#print axioms cdxSolV3B_actual_parent_reserve
#print axioms cdxSolV3B_actual_threeSite_central_annulusGuard
end Poincare4DModern.Core
