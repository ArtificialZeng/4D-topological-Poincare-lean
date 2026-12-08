import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanSelectedSelfPairs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D

/-! A local displacement bound on two preimage patches of an actual
Euclidean B self-intersection. The rest of the disk and the other branches
may move freely. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Clamp the displacement of a competitor in Euclidean space, preserving
its values wherever the original displacement is at most the cutoff. -/
private theorem clamp_displacement (c f : C(ClosedD2,Euc4)) {t : ℝ} (ht : 0 < t) :
    ∃ g : C(ClosedD2,Euc4), (∀ w, dist (c w) (g w) ≤ t) ∧
      ∀ w, dist (c w) (f w) ≤ t → g w = f w := by
  let d (w : ClosedD2) := f w - c w
  have hd : Continuous d := f.continuous.sub c.continuous
  let m (w : ClosedD2) := max t ‖d w‖
  have hm (w) : 0 < m w := ht.trans_le (le_max_left ..)
  have hc : Continuous m := continuous_const.max hd.norm
  let g : C(ClosedD2,Euc4) := ⟨fun w => c w + (t / m w) • d w,
    c.continuous.add ((continuous_const.div hc (fun w => (hm w).ne')).smul hd)⟩
  refine ⟨g,?_,?_⟩
  · intro w
    change dist (c w) (c w + (t / m w) • d w) ≤ t
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (div_nonneg ht.le (hm w).le)]
    calc
      t / m w * ‖d w‖ ≤ t / m w * m w := by
        exact mul_le_mul_of_nonneg_left (le_max_right ..) (div_nonneg ht.le (hm w).le)
      _ = t := div_mul_cancel₀ _ (hm w).ne'
  · intro w hw
    have h : ‖d w‖ ≤ t := by simpa [d,← dist_eq_norm,dist_comm] using hw
    simp [g,m,max_eq_left h,ht.ne',d]

/-- For arbitrary disjoint source neighborhoods around a transverse
self-intersection, some displacement is required on their union even when
the competitor moves arbitrarily far outside it. -/
theorem cdxAstra25_transverse_self_displacement_on_patches
    {I : Type} {K : Set Euc4} {b : I → FramedDiskBoundary Euc4 K}
    {C₀ : ∀ i, SmoothCap4D (b i)} {o : SmoothOrientation4D Euc4}
    {Z : Set Euc4} {F : I → Set Euc4}
    (H : Extra05EGenericCapFamily b C₀ o Z F) {i : I} {a b' : ClosedD2}
    (hne : a ≠ b') (hit : (H.C i).disc.core a = (H.C i).disc.core b')
    {U V : Set Euc2} (hU : IsOpen U) (hV : IsOpen V)
    (ha : a.1 ∈ U) (hb : b'.1 ∈ V) :
    ∃ δ > 0, ∀ f : C(ClosedD2,Euc4),
      (∀ u v : ClosedD2, u.1 ∈ U → v.1 ∈ V → f u ≠ f v) →
      ∃ w : ClosedD2, w.1 ∈ U ∪ V ∧ δ ≤ dist ((H.C i).disc.core w) (f w) := by
  have eqn : discCoreMap4D (H.C i).disc a.1 = discCoreMap4D (H.C i).disc b'.1 := by
    simpa only [discCoreMap4D_eq_core] using hit
  have ht := (manifoldTransverseSign4D_ne_zero_iff_transverse o eqn).mp (H.self_tr i a b' hne hit)
  have hinner := H.hit_lt_rcol_self i a b' hne hit
  obtain ⟨ε,hε,hstable⟩ := cdxUltra25_transverse_caps_local_repair_hits (H.C i) (H.C i) a b'
    (hU.inter isOpen_ball) (hV.inter isOpen_ball) inter_subset_right inter_subset_right
    ⟨ha,mem_ball_zero_iff.mpr (hinner.1.trans (H.hr_col i).2)⟩
    ⟨hb,mem_ball_zero_iff.mpr (hinner.2.trans (H.hr_col i).2)⟩ hit ht
  refine ⟨ε/2,half_pos hε,?_⟩
  intro f hsep
  by_contra! hclose
  obtain ⟨g,hg,heq⟩ := clamp_displacement (H.C i).disc.core f (half_pos hε)
  have hglob := fun w => (hg w).trans_lt (half_lt_self hε)
  obtain ⟨u,v,hu,hv,hg'⟩ := hstable g g hglob hglob
  exact hsep u v hu.1 hv.1 ((heq u (hclose u (Or.inl hu.1)).le).symm.trans
    (hg'.trans (heq v (hclose v (Or.inr hv.1)).le)))

/-- A legal Euclidean separator and positive-genus Stage-1 handle for which
every all-Case-A reconstruction must displace the core on at least one of
two arbitrarily small prescribed source patches of the same B cap, even
when the reconstruction chooses its own separator on this handoff. -/
theorem cdxAstra25_euclidean_caseA_source_displacement (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η))
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P)
      (hL : SwarmCliffordModelLiftEq_v5 Q) (oc : Sub24OutwardCaps Q hL)
      (probe : Sub24ForeignBaseProbe Q hL) (ε : SwarmV5.SwarmV4CapLabel Q → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1)
      (H : Cdx25p1CorridorGenericFamily sep)
      (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (a b : ClosedD2),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η) P Q hL ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      (∀ l, ε ⟨l,extra05_capAIdx Q l⟩ ≤ oc.toF3S2.deltaInjA l/2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) S1 ∧
      2 ≤ (S1.T y.1).stage.toThickened.genus ∧ y.2.1.isRight = true ∧
      (s2bZcore sep y).Nonempty ∧ a ≠ b ∧ (H.C y).disc.core a = (H.C y).disc.core b ∧
      (∃ (S : Extra05EPunctureSelection H) (p : S2BPuncIdx S),
        p.1 = y ∧ (S.partner p.1 p.2).1 = y) ∧
      (∀ S : Extra05EPunctureSelection H, CdxAstra25SelectedSelfPair S y a b) ∧
      ∀ U V : Set Euc2, IsOpen U → IsOpen V → a.1 ∈ U → b.1 ∈ V → Disjoint U V →
        ∃ δ > 0, ∀ (R : Extra05Round1SeparatedCapsV2 η Q hL oc S1)
          (G : Cdx25p1CorridorGenericFamily R) (S : Extra05EPunctureSelection G),
          (∀ p : S2BPuncIdx S, (S.partner p.1 p.2).1.2.1.isRight = false) →
          ∃ w : ClosedD2, w.1 ∈ U ∪ V ∧ δ ≤ dist ((H.C y).disc.core w) ((G.C y).disc.core w) := by
  intro P
  obtain ⟨Q,hL,oc,probe,ε,S1,sep,k,_,_,_,x,y,H,_,_,a,b,hprot,_,_,hε,hAeps,hclear,_,hg,_,_,hy,_,_,_,hB,_,hZ,_,hn,_,hh,⟨Sel,_,p,_,hp,_,hp'⟩,hs⟩ :=
    cdxAstra25_euclidean_legal_selected_self_pairs η
  refine ⟨Q,hL,oc,probe,ε,S1,sep,H,y,a,b,hprot,hε,hAeps,hclear,hy ▸ hg,hB,hZ,hn,hh,
    ⟨Sel,p,hp,hp'⟩,fun S => (hs S).2,?_⟩
  intro U V hU hV ha hb hd
  obtain ⟨δ,hδ,hgap⟩ := cdxAstra25_transverse_self_displacement_on_patches H hn hh hU hV ha hb
  refine ⟨δ,hδ,?_⟩
  intro R G S hA
  apply hgap (G.C y).disc.core
  intro u v hu hv he
  have huv : u ≠ v := fun e => disjoint_left.mp hd hu (e ▸ hv)
  have hbad {s t : ClosedD2} (hs : s ∈ S.P y) (hp : S.partner y ⟨s,hs⟩ = (y,t)) : False := by
    have h := hA ⟨y,s,hs⟩
    change (S.partner y ⟨s,hs⟩).1.2.1.isRight = false at h
    rw [hp,hB] at h
    contradiction
  rcases cdxAstra25_selected_self_hit_exact S huv he with ⟨h,h',_⟩ | ⟨h,h',_⟩ <;> exact hbad h h'

#print axioms cdxAstra25_transverse_self_displacement_on_patches
#print axioms cdxAstra25_euclidean_caseA_source_displacement
end Poincare4DModern.Core
