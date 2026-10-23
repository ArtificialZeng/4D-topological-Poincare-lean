import StagePositiveInjectionTarget
import PositiveSeamReconstruction

/-!
# CL-ACTUAL-STAGE-POSITIVE-INJECTION: proof

For EVERY original `T` and `N`, root's SEALED glued `actualRay` (`f6be9c053`) is injective on `{p | p.2 ≠ 0}`.

1. **Reduction.** Root's `piece_cover` and `actualRay_local`: both base points are local pieces `indexIn i a`, and the
   rays are `stageBlock d v (localRay d v (a,s))`. Order the levels `d ≤ e` (`le_total`).
2. **Same level** (`same_level`, injective `stageBlock`). `localRay` is injective at positive times (`localRay_inj`):
   - below the top, root's `globalRay_injOn_positive` on the literal cut;
   - at the top, my `blockRay_inj_positive`.
3. **Adjacent level** (`adjacent_level`, then canonical `adjacent_block_equal_iff`). One `a₀` has parent value
   `explicitAttachMap a₀` and child value `correctedMark a₀`.
   - My `parent_reconstruct` and `child_global_reconstruct`/`child_block_reconstruct` (`71a2a46e9`) give rim bases
     `c`, `u` with `a₀ = radialMark s c = radialMark t u`.
   - `clock_unique` gives `s = t` and `c = u`.
   - `complete_corrected_seam` at `c` identifies the two Stage base points.
4. **Far levels** never meet (`far_levels`).

No injection, avoidance, seam-reconstruction, compatibility, MC, chart or framing premise. NOT claimed: avoidance,
cover and negative fields (root's), the full Stage MC, infinite Casson, DET, the original theorem.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStagePositiveInjectionProof
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageOffSeam ActualFiniteStageRays
open ActualPositiveSeamReconstructionProof (parent_reconstruct child_block_reconstruct child_global_reconstruct
  clock_unique blockRay_inj_positive)

variable (T : LevelTree) (N : ℕ)

/-- Below the top, root's local ray is the glued all-port ray on the literal cut. -/
theorem localRay_cut_eq (d : ℕ) (v : Vertex T d) (h : d < N) (a : LocalBoundary T N d v) (t : I) :
    localRay T N d v (a,t) =
      ActualGlobalPortRay.globalRay (T.sign d v) (radii (T.sign d v)).W (radii (T.sign d v)).R
        (radii (T.sign d v)).scope (radii (T.sign d v)).inner (radii (T.sign d v)).outer
        (cutLift T N d v h a,t) := by
  classical
  simp only [localRay,dite_eq_left h,ContinuousMap.comp_apply,ContinuousMap.coe_mk]

/-- At the top, root's local ray is the original block ray. -/
theorem localRay_top_eq (d : ℕ) (v : Vertex T d) (h : ¬ d < N) (a : LocalBoundary T N d v) (t : I) :
    localRay T N d v (a,t) =
      ActualKinkyBlockMappingCylinder.blockRay (T.sign d v) (positiveLift T N d v h a,t) := by
  classical
  simp only [localRay,dite_eq_right h,ContinuousMap.comp_apply,ContinuousMap.coe_mk]

/-- Root's local ray is injective at positive times. -/
theorem localRay_inj (d : ℕ) (v : Vertex T d) {a b : LocalBoundary T N d v} {s t : I} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : localRay T N d v (a,s) = localRay T N d v (b,t)) : a = b ∧ s = t := by
  by_cases hd : d < N
  · rw [localRay_cut_eq T N d v hd, localRay_cut_eq T N d v hd] at h
    have hp := ActualGlobalPortRay.globalRay_injOn_positive (T.sign d v) (radii (T.sign d v)).W
      (radii (T.sign d v)).R (radii (T.sign d v)).scope (radii (T.sign d v)).inner (radii (T.sign d v)).outer
      (show (cutLift T N d v hd a,s) ∈ {p : ActualGlobalPortRay.Cut (T.sign d v) × I | p.2 ≠ 0} from hs)
      (show (cutLift T N d v hd b,t) ∈ {p : ActualGlobalPortRay.Cut (T.sign d v) × I | p.2 ≠ 0} from ht) h
    obtain ⟨h1,h2⟩ := Prod.mk.inj hp
    exact ⟨Subtype.ext (congrArg (fun x : ActualGlobalPortRay.Cut (T.sign d v) => x.val.val) h1),h2⟩
  · rw [localRay_top_eq T N d v hd, localRay_top_eq T N d v hd] at h
    obtain ⟨h1,h2⟩ := blockRay_inj_positive (T.sign d v) hs ht h
    have h3 := congrArg Subtype.val h1
    exact ⟨Subtype.ext h3,h2⟩

/-- **Ordered collision.** Two positive-time local rays meeting in the Stage, at levels `d ≤ e`, have the SAME Stage
base point and the SAME time. -/
theorem ordered_collision {d e : ℕ} (hd : d ≤ N) (he : e ≤ N) (hde : d ≤ e) (v : Vertex T d) (w : Vertex T e)
    (a : LocalBoundary T N d v) (b : LocalBoundary T N e w) {s t : I} (hs : s ≠ 0) (ht : t ≠ 0)
    (hab : stageBlock T N d hd v (localRay T N d v (a,s)) = stageBlock T N e he w (localRay T N e w (b,t))) :
    stageBlock T N d hd v a.val = stageBlock T N e he w b.val ∧ s = t := by
  by_cases hsame : d = e
  · subst e
    have hv := same_level T N hab
    subst w
    have hl := (isClosedEmbedding_stageBlock T N d hd v).injective hab
    obtain ⟨rfl,rfl⟩ := localRay_inj T N d v hs ht hl
    exact ⟨rfl,rfl⟩
  · have hlt : d < e := lt_of_le_of_ne hde hsame
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | hfar
    · subst e
      have hv := adjacent_level T N hab
      subst v
      obtain ⟨a0,ha0,hb0⟩ := (InfiniteCorrected.adjacent_block_equal_iff T d w _ _).mp (nodeBlock_eq_of_stage T N hab)
      have hdN : d < N := Nat.lt_of_succ_le he
      rw [localRay_cut_eq T N d _ hdN] at ha0
      obtain ⟨c,hc,hcb,hca⟩ := parent_reconstruct (T.sign d (T.children d w).1) (fun _ => T.kinkCount (d+1) w)
        (radii _).W (radii _).R (radii _).scope (radii _).inner (radii _).outer (T.children d w).2
        (cutLift T N d _ hdN a) s a0 hs ha0
      have key : ∃ u : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w),
          u ∈ FiniteCorrectedOuterMark.torusBoundary (T.kinkCount (d+1) w) ∧
          b.val = FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) u ∧
          a0 = ActualParametricPortSeamNext.radialMark t u := by
        by_cases hd1 : d+1 < N
        · rw [localRay_cut_eq T N (d+1) w hd1] at hb0
          exact child_global_reconstruct (T.sign (d+1) w) (radii _).W (radii _).R (radii _).scope (radii _).inner
            (radii _).outer (cutLift T N (d+1) w hd1 b) t a0 ht hb0
        · rw [localRay_top_eq T N (d+1) w hd1] at hb0
          exact child_block_reconstruct (T.sign (d+1) w) (positiveLift T N (d+1) w hd1 b) t a0 ht hb0
      obtain ⟨u,hu,hub,hua⟩ := key
      obtain ⟨rfl,rfl⟩ := clock_unique c u s t hc hu hs ht (hca.symm.trans hua)
      refine ⟨?_,rfl⟩
      have hcb' : a.val = CoreFramedTubeBridge.explicitAttachMap (T.sign d (T.children d w).1)
          (fun _ => T.kinkCount (d+1) w) (T.children d w).2 c := hcb
      rw [hcb',hub]
      exact complete_corrected_seam T N d he w c
    · exact False.elim (far_levels T N (Nat.succ_le_of_lt hfar) _ _ hab)

/-- **The frozen target.** -/
theorem stagePositiveInjectionTarget_holds : ActualStagePositiveInjectionNext.stagePositiveInjectionTarget := by
  intro T N
  rintro ⟨p,s⟩ hs ⟨q,t⟩ ht h
  have hs' : s ≠ 0 := hs
  have ht' : t ≠ 0 := ht
  have hp : p ∈ ⋃ i : BlockIndex T N, piece T N i := by rw [piece_cover]; trivial
  have hq : q ∈ ⋃ i : BlockIndex T N, piece T N i := by rw [piece_cover]; trivial
  obtain ⟨i,a,rfl⟩ := mem_iUnion.mp hp
  obtain ⟨j,b,rfl⟩ := mem_iUnion.mp hq
  change actualRay T N (indexIn T N i a,s) = actualRay T N (indexIn T N j b,t) at h
  rw [actualRay_local,actualRay_local] at h
  change stageBlock T N i.1 _ i.2 (localRay T N i.1 i.2 (a,s)) =
    stageBlock T N j.1 _ j.2 (localRay T N j.1 j.2 (b,t)) at h
  rcases le_total (i.1 : ℕ) j.1 with hij | hji
  · obtain ⟨hab,rfl⟩ := ordered_collision T N _ _ hij i.2 j.2 a b hs' ht' h
    exact Prod.ext (Subtype.ext hab) rfl
  · obtain ⟨hab,rfl⟩ := ordered_collision T N _ _ hji j.2 i.2 b a ht' hs' h.symm
    exact Prod.ext (Subtype.ext hab.symm) rfl

end Poincare4D.ActualStagePositiveInjectionProof

#print axioms Poincare4D.ActualStagePositiveInjectionProof.stagePositiveInjectionTarget_holds
