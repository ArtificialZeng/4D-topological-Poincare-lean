import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02B_NeckToDonorFibre4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_51_DirectMeridianBudget4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SequentialWhitneyFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous selection of disjoint regular exterior annuli. Each new
closed annulus is separated from each earlier one by passing the finite
union of earlier annuli through the closed-obstacle parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}


/-- For countably many requests, assign pairwise disjoint thick annuli,
including all rims. Different requests may use the same incoming ray or
the same retained pole. Their exterior normal radii are chosen adaptively. -/
theorem cdxAstraV3B_disjoint_halfway_exterior_tubes
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    {J : Type} [Countable J] (k : J → Qv.Q.S.κ) (j : ∀ i, Fin (S1.C (k i)).g)
    (hp : ∀ i, S1.isParTorus (k i) (j i)) (θ : J → BoundaryS1) (z : J → Euc2)
    (hz : ∀ i, ‖z i‖ < 1/2)
    (hzc : ∀ i j, (S1.δ (k i)).1 j < ‖z i - (S1.C (k i)).u j‖)
    (Z : J → Set M) (hZ : ∀ i, IsClosed (Z i))
    (hClear : ∀ i, Disjoint (S1.B.swarmRetainedBase S1.ρ (k i)) (Z i)) :
    ∃ A : J → Cdx25B2RegularAnnulus M, Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      ((∀ l, {i : J | k i = l}.Finite) → LocallyFinite (fun i => (A i).F '' cdx25B_annulus)) ∧
      ∀ i, ∃ t R : ℝ, 1/4-1/1024 < t ∧ t < 1/4 ∧ 1 < R ∧ R < 9/8 ∧
        (∀ u : BoundaryS1, (A i).F (euc2ProdToEuc4 (u.1,0)) =
          (S1.t (k i)).torusMap (j i) (torusChordMap (euc2ProdToEuc4 (t • (θ i).1,R • u.1)))) ∧
        (∀ u : BoundaryS1, (A i).F (euc2ProdToEuc4 ((3/2:ℝ) • u.1,0)) =
          (S1.B.base (k i)).F (S1.ρ (k i)) (euc2ProdToEuc4 (z i,R • u.1))) ∧
        Disjoint ((A i).F '' cdx25B_annulus) (Z i ∪ ⋃ l, (S1.T l).stage.toThickened.thickening) ∧
        (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N (k i)) ∧
        HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill)) ((A i).F '' cdx25B_annulus) := by
  classical
  let B := ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening
  let carrier (A : Cdx25B2RegularAnnulus M) := A.F '' cdx25B_annulus
  let Good (i : J) (A : Cdx25B2RegularAnnulus M) : Prop :=
    ∃ t R : ℝ, 1/4-1/1024 < t ∧ t < 1/4 ∧ 1 < R ∧ R < 9/8 ∧
      (∀ u : BoundaryS1, A.F (euc2ProdToEuc4 (u.1,0)) =
        (S1.t (k i)).torusMap (j i) (torusChordMap (euc2ProdToEuc4 (t • (θ i).1,R • u.1)))) ∧
      (∀ u : BoundaryS1, A.F (euc2ProdToEuc4 ((3/2:ℝ) • u.1,0)) =
        (S1.B.base (k i)).F (S1.ρ (k i)) (euc2ProdToEuc4 (z i,R • u.1))) ∧
      Disjoint (carrier A) (Z i ∪ B) ∧ carrier A ⊆ interior (S1.B.N (k i)) ∧
      HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (carrier A)
  let T i := {A : Cdx25B2RegularAnnulus M // Good i A}
  have inside (i) : S1.B.swarmRetainedBase S1.ρ (k i) ⊆ B := by
    intro p h
    apply mem_iUnion.mpr
    refine ⟨k i,?_⟩
    rw [S1.stage1_thickening_eq]
    exact Or.inl h
  have fresh (i : J) (F : Set M) (hF : IsClosed F) (hFB : Disjoint B F) :
      ∃ a : T i, Disjoint (carrier a.1) F := by
    have hN : Disjoint (S1.B.swarmRetainedBase S1.ρ (k i)) (interior (S1.B.N (k i)))ᶜ :=
      disjoint_left.mpr fun _ hm hn => hn (S1.B.base_sub (k i) (S1.ρ (k i)) hm)
    obtain ⟨t,R,A,ht,ht',hR,hR',hI,hO,hD⟩ := cdxAstraV3B_halfway_neck_to_retained_fibre H
      (k i) (j i) (hp i) (θ i) (z i) (hz i) (hzc i) (((hZ i).union hF).union isOpen_interior.isClosed_compl)
      (((hClear i).union_right (hFB.mono_left (inside i))).union_right hN)
    have hOld : Disjoint (carrier A) ((Z i ∪ F) ∪ B) :=
      hD.mono_right (union_subset_union_left _ subset_union_left)
    have hSub : carrier A ⊆ interior (S1.B.N (k i)) := by
      intro x hx
      by_contra hn
      exact disjoint_left.mp hD hx (Or.inl (Or.inr hn))
    exact ⟨⟨A,t,R,ht,ht',hR,hR',hI,hO,hOld.mono_right (union_subset_union_left _ subset_union_left),
      hSub,(S1.B.N_small (k i)).mono (hSub.trans interior_subset)⟩,
      hOld.mono_right (subset_union_right.trans subset_union_left)⟩
  have free (i : J) (u : T i) : Disjoint B (carrier u.1) := by
    obtain ⟨_,_,_,_,_,_,_,_,hd,_,_⟩ := u.2
    exact (hd.mono_right subset_union_right).symm
  obtain ⟨e,hinj⟩ := Countable.exists_injective_nat J
  have step (i : J) (past : ∀ l : J, e l < e i → T l) :
      ∃ a : T i, ∀ l (h : e l < e i), Disjoint (carrier a.1) (carrier (past l h).1) := by
    let L := {l : J // e l < e i}
    let _ : Finite L := Finite.of_injective (fun l : L => (⟨e l.1,l.2⟩ : Fin (e i)))
      (fun _ _ h => Subtype.ext (hinj (congrArg Fin.val h)))
    let F (l : L) := carrier (past l.1 l.2).1
    have hF (l : L) : IsClosed (F l) := (cdx25B_annulus_compact.image_of_continuousOn
      ((past l.1 l.2).1.hcd.continuousOn.mono (past l.1 l.2).1.hSub)).isClosed
    obtain ⟨a,h⟩ := fresh i (⋃ l, F l) (isClosed_iUnion_of_finite hF)
      (disjoint_iUnion_right.mpr (fun l => free l.1 (past l.1 l.2)))
    exact ⟨a,fun l hl => h.mono_right (subset_iUnion F ⟨l,hl⟩)⟩
  obtain ⟨f,hf,_⟩ := stage3_exists_ordered_compatible_family (A := T) e
    (fun _ _ a b => Disjoint (carrier a.1) (carrier b.1)) (fun _ _ _ _ _ _ => True)
    (fun i => (fresh i ∅ isClosed_empty (Set.disjoint_empty B)).nonempty)
    (fun i prev _ => by obtain ⟨a,h⟩ := step i prev; exact ⟨a,h,fun _ _ _ _ _ => trivial⟩)
  refine ⟨fun i => (f i).1,?_,?_,fun i => (f i).2⟩
  · intro i l hil
    rcases lt_or_gt_of_ne (hinj.ne hil) with h | h
    · exact (hf l i h).symm
    · exact hf i l h
  · intro hFin x
    obtain ⟨U,hU,hfinit⟩ := S1.B.N_lf x
    refine ⟨U,hU,(hfinit.biUnion fun l _ => hFin l).subset ?_⟩
    rintro i ⟨w,hw,hwu⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,hsub,_⟩ := (f i).2
    exact mem_biUnion (x := k i) ⟨w,interior_subset (hsub hw),hwu⟩ rfl


#print axioms cdxAstraV3B_disjoint_halfway_exterior_tubes
end Poincare4DModern.Core
