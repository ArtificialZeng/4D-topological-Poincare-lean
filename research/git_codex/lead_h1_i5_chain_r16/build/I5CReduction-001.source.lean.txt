import I5COuterSite
import I5CPeelStep
import H1I2CompactFrontier

/-!
# §10 H1 Improvement 5 (`I5C`) — Compiled Reduction `i5GeometryW_of_leaves`

Reduces the frozen target `Poincare4D.H1.Handle.i5GeometryW R` (and `i5GeometryR2 R`) to the
seven frozen leaves of `I5CStatements.lean` via a single-handle (`j = 1`) back-and-forth trading
induction on the exact upfront step budget `L = ∑ i, ((interiorMeetComps X (D i)).ncard + 1)`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1I2

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Congruence for `GeneratesPi1Normal` and support separation -/

private theorem path_congr_eq {M : Type*} [TopologicalSpace M] {a b : M}
    (hab : a = b) (γ₁ : Path a a) (γ₂ : Path b b) (h : ∀ t, γ₁ t = γ₂ t) :
    ∀ x : M, ∀ β : Path x a, ∃ β' : Path x b,
      fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦γ₁⟧) =
        fundamentalGroupChangeBasepoint β' (CategoryTheory.End.of ⟦γ₂⟧) := by
  subst hab; have hγ : γ₁ = γ₂ := by ext t; exact h t
  subst hγ; exact fun _ β => ⟨β, rfl⟩

theorem generatesPi1Normal_of_val_eq {Y : Set (W U)} {r : ℕ}
    {base₁ base₂ : Fin r → frontier Y}
    {loop₁ : ∀ i, Path (base₁ i) (base₁ i)} {loop₂ : ∀ i, Path (base₂ i) (base₂ i)}
    (h : ∀ i t, (loop₁ i t).val = (loop₂ i t).val)
    (hgen : GeneratesPi1Normal base₁ loop₁) : GeneratesPi1Normal base₂ loop₂ := by
  intro x
  refine top_unique ((hgen x).symm.le.trans (Subgroup.normalClosure_mono ?_))
  rintro g ⟨i, β, rfl⟩
  have hbase : base₁ i = base₂ i := Subtype.ext (by
    have h0 := h i 0; rw [(loop₁ i).source, (loop₂ i).source] at h0; exact h0)
  obtain ⟨β', hβ'⟩ := path_congr_eq hbase (loop₁ i) (loop₂ i) (fun t => Subtype.ext (h i t)) x β
  exact ⟨i, β', hβ'⟩

private theorem exists_compact_support {K F B : Set (W U)}
    (hK : IsCompact K) (hF : IsClosed F) (hB : IsOpen B) (hKB : K ⊆ B) (hKF : Disjoint K F) :
    ∃ O : Set (W U), IsOpen O ∧ K ⊆ O ∧ closure O ⊆ B ∧ Disjoint (closure O) F ∧
      IsCompact (closure O) := by
  haveI : LocallyCompactSpace (W U) := ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  obtain ⟨O, hO, hKO, hcl, hcomp⟩ := exists_open_between_and_isCompact_closure hK
    (hB.inter hF.isOpen_compl) (subset_inter hKB hKF.subset_compl_right)
  exact ⟨O, hO, hKO, hcl.trans inter_subset_left,
    subset_compl_iff_disjoint_right.mp (hcl.trans inter_subset_right), hcomp⟩

private theorem invUpTo_four_of_inv123_inv4 {n : ℕ} {Y : Set (W U)}
    (h123 : InvUpTo 3 n Y) (h4 : Inv4 n Y) : InvUpTo 4 n Y :=
  ⟨fun _ => h123.1 (by omega), fun _ => h123.2.1 (by omega), fun _ => h123.2.2.1 (by omega),
    fun _ => h4, fun h => absurd h (by omega)⟩

private theorem invUpTo_three_of_four {n : ℕ} {X : Set (W U)} (h : InvUpTo 4 n X) : InvUpTo 3 n X :=
  ⟨fun _ => h.1 (by omega), fun _ => h.2.1 (by omega), fun _ => h.2.2.1 (by omega),
    fun h4 => absurd h4 (by omega), fun h5 => absurd h5 (by omega)⟩

/-! ## Exact step-budget induction for back-and-forth interior 2-handle trading -/

def diskBudget (X : Set (W U)) {N : NeatFrontier U X} {B : Set (W U)} {r : ℕ}
    (D : Fin r → TransverseInteriorDisk X N B) : ℕ :=
  ∑ i : Fin r, ((interiorMeetComps X (D i)).ncard + 1)

private theorem trade_induction
    (hPeel : InnermostDiskPeelingLeaf U) (hPi1 : InteriorTwoHandlePi1Leaf U)
    (hInv123 : InteriorTwoHandleInv123Leaf U) (hInv4 : InteriorTwoHandleInv4Leaf U)
    (B : Set (W U)) (hB : IsOpen B) (n : ℕ) :
    ∀ (budget r : ℕ) (X : Set (W U)) (N : NeatFrontier U X),
      IsClosed X → InvUpTo 4 n X →
      ∀ (D : Fin r → TransverseInteriorDisk X N B),
        Pairwise (fun i j => Disjoint (D i).disk (D j).disk) →
        GeneratesPi1Normal (fun i => (D i).boundaryBase) (fun i => (D i).boundaryLoop) →
        diskBudget X D = budget →
        iterProg (stepW i5Allowed) budget B X N (fun Y _ => InvUpTo 5 n Y)
  | 0, r, X, N, _, hInv4X, D, _, hgen, hbud => by
    cases r with
    | zero =>
      have hgen0 : GeneratesPi1Normal (M := frontier X) (r := 0) Fin.elim0 (fun i => Fin.elim0 i) :=
        generatesPi1Normal_of_val_eq (fun i => Fin.elim0 i) hgen
      have hInv5 : Inv5 X := (generatesPi1Normal_zero_iff_inv5 X).mp hgen0
      exact ⟨fun _ => hInv4X.1 (by omega), fun _ => hInv4X.2.1 (by omega),
        fun _ => hInv4X.2.2.1 (by omega), fun _ => hInv4X.2.2.2.1 (by omega), fun _ => hInv5⟩
    | succ r' =>
      exfalso
      have hpos : 0 < diskBudget X D := by
        unfold diskBudget
        rw [Fin.sum_univ_succ]
        omega
      omega
  | k + 1, 0, _, _, _, _, _, _, _, hbud => by
    exfalso; unfold diskBudget at hbud; simp at hbud
  | k + 1, r' + 1, X, N, hX, hInv4X, D, hdisj, hgen, hbud => by
    by_cases hne : (interiorMeet X (D 0)).Nonempty
    · -- Innermost peeling step on `D 0`
      have hfin0 : (interiorMeetComps X (D 0)).Finite := (hPeel X N B (D 0)).1
      obtain ⟨mode, e, V, he_sm, he_inj, he_imm, he_ball, hV_open, hV_ball, he_V,
        he_sph, he_side, he_trans, hV_opp⟩ := (hPeel X N B (D 0)).2 hne
      let S₀ : HandleSiteR2 X N mode :=
        peelSite (D 0) he_sm he_inj he_imm he_ball he_sph he_side he_trans
      let S : Fin 1 → HandleSiteR2 X N mode := fun _ => S₀
      have hS_disk : (S 0).disk = (D 0).map '' (e '' closedBall 0 1) := by
        change (D 0).map ∘ e '' closedBall 0 1 = _; rw [image_comp]
      have hK : IsCompact (S 0).disk := by
        rw [hS_disk]; exact ((isCompact_closedBall _ _).image he_sm.continuous).image (D 0).smooth.continuous
      let F : Set (W U) :=
        ((D 0).map '' (closedBall 0 1 \ V)) ∪ ⋃ j : Fin r', (D j.succ).disk
      have hF : IsClosed F := by
        refine IsClosed.union ?_ ?_
        · exact (((isCompact_closedBall (0 : Disk 2) 1).diff hV_open).image (D 0).smooth.continuous).isClosed
        · exact (isCompact_iUnion fun j : Fin r' => (isCompact_closedBall _ _).image (D j.succ).smooth.continuous).isClosed
      have hKB : (S 0).disk ⊆ B := by
        rw [hS_disk]
        exact (image_mono (he_ball.trans ball_subset_closedBall)).trans (D 0).in_band
      have hKF : Disjoint (S 0).disk F := by
        rw [hS_disk, disjoint_union_right]
        refine ⟨?_, disjoint_iUnion_right.mpr fun j => ?_⟩
        · rw [disjoint_left]
          rintro w ⟨u, hu, rfl⟩ ⟨v, ⟨hv_cb, hv_nV⟩, hEq⟩
          have hu_cb : u ∈ closedBall (0 : Disk 2) 1 := ball_subset_closedBall (he_ball hu)
          have : u = v := (D 0).injOn hu_cb hv_cb hEq.symm
          subst this; exact hv_nV (he_V hu)
        · exact (hdisj (Fin.succ_ne_zero j).symm).mono_left
            (image_mono (he_ball.trans ball_subset_closedBall))
      obtain ⟨O, hO, hSO, hOB, hOF, hOcomp⟩ := exists_compact_support hK hF hB hKB hKF
      have hO_avoid0 : Disjoint ((D 0).map '' (closedBall 0 1 \ V)) (closure O) :=
        (hOF.mono_right subset_union_left).symm
      have hO_avoid_succ : ∀ j : Fin r', Disjoint (D j.succ).disk (closure O) := fun j =>
        (hOF.mono_right ((subset_iUnion _ j).trans subset_union_right)).symm
      refine ⟨mode, 1, S, fun _ => ⟨rfl, rfl⟩,
        fun i i' h => absurd (Subsingleton.elim i i') h,
        O, hO, fun _ => hSO, subset_closure.trans hOB, fun Res => ?_⟩
      have hInv4' : InvUpTo 4 n Res.tail := invUpTo_four_of_inv123_inv4
        (hInv123 mode n X N hX (invUpTo_three_of_four hInv4X) S rfl rfl O hO hOcomp hSO Res)
        (hInv4 mode n X N hX (hInv4X.2.2.2.1 (by omega)) S rfl rfl O hO hSO Res)
      obtain ⟨D0', hD0_map, _, hC0_mem, hcomps0⟩ :=
        peel_step (D 0) he_sm hV_open hV_ball he_V he_sph he_side hV_opp hO_avoid0 S hS_disk Res
      let D' : Fin (r' + 1) → TransverseInteriorDisk Res.tail Res.neat B :=
        Fin.cons D0' (fun j => (D j.succ).transferOffClosure Res.neat Res.outside (hO_avoid_succ j))
      have hD'_map : ∀ i, (D' i).map = (D i).map := fun i => by
        refine Fin.cases ?_ (fun _ => rfl) i; exact hD0_map
      have hdisj' : Pairwise (fun i j => Disjoint (D' i).disk (D' j).disk) := by
        intro i j hij
        simpa only [TransverseInteriorDisk.disk, hD'_map] using hdisj hij
      have hloop_avoid : ∀ (i : Fin (r' + 1)) (t : unitInterval), ((D i).boundaryLoop t).val ∉ closure O := by
        intro i t
        refine Fin.cases ?_ (fun j => ?_) i
        · have hnzV : circlePoint t ∉ V := fun hv =>
            (mem_sphere_zero_iff_norm.mp (circlePoint_mem_sphere t)).not_lt
              (mem_ball_zero_iff.mp (hV_ball hv))
          exact disjoint_left.mp hO_avoid0
            ⟨circlePoint t, ⟨sphere_subset_closedBall (circlePoint_mem_sphere t), hnzV⟩, rfl⟩
        · exact disjoint_left.mp (hO_avoid_succ j)
            ⟨circlePoint t, sphere_subset_closedBall (circlePoint_mem_sphere t), rfl⟩
      have hgen' : GeneratesPi1Normal (fun i => (D' i).boundaryBase) (fun i => (D' i).boundaryLoop) := by
        have hlift := (hPi1 mode X N hX S rfl rfl O hO hSO Res).1 (r' + 1)
          (fun i => (D i).boundaryBase) (fun i => (D i).boundaryLoop) hloop_avoid hgen
        exact generatesPi1Normal_of_val_eq (fun i t => (congrFun (hD'_map i) (circlePoint t)).symm) hlift
      have hbud' : diskBudget Res.tail D' = k := by
        have hnc0 : (interiorMeetComps Res.tail D0').ncard + 1 = (interiorMeetComps X (D 0)).ncard := by
          have h1 := Set.ncard_insert_of_notMem (a := e '' sphere 0 1)
            (s := interiorMeetComps X (D 0) \ {e '' sphere 0 1})
            (fun h => h.2 (mem_singleton _)) (hfin0.subset sdiff_subset)
          rw [Set.insert_diff_self_of_mem hC0_mem] at h1
          rw [hcomps0, ← h1]
        have hnc_succ : ∀ j : Fin r',
            (interiorMeetComps Res.tail (D' j.succ)).ncard = (interiorMeetComps X (D j.succ)).ncard := by
          intro j
          have hm := interiorMeet_transferOffClosure Res.neat Res.outside (D j.succ) (hO_avoid_succ j)
          change (interiorMeetComps Res.tail ((D j.succ).transferOffClosure Res.neat Res.outside (hO_avoid_succ j))).ncard = _
          simp only [interiorMeetComps, hm]
        have hsum : diskBudget Res.tail D' + 1 = diskBudget X D := by
          unfold diskBudget
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have h0 : D' 0 = D0' := rfl
          have hs : ∑ j : Fin r', ((interiorMeetComps Res.tail (D' j.succ)).ncard + 1) =
              ∑ j : Fin r', ((interiorMeetComps X (D j.succ)).ncard + 1) :=
            Finset.sum_congr rfl fun j _ => by rw [hnc_succ j]
          rw [h0, hs]; omega
        omega
      exact trade_induction hPeel hPi1 hInv123 hInv4 B hB n k (r' + 1)
        Res.tail Res.neat Res.closed hInv4' D' hdisj' hgen' hbud'
    · -- Outermost step on `D 0`, dropping `D 0`
      have hempty : interiorMeet X (D 0) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      obtain ⟨mode, S₀, hk, hp, hS_disk, hbdry⟩ := outerSite_of_empty_interiorMeet hX (D 0) hempty
      let S : Fin 1 → HandleSiteR2 X N mode := fun _ => S₀
      have hK : IsCompact (S 0).disk := by
        rw [hS_disk]; exact (isCompact_closedBall _ _).image (D 0).smooth.continuous
      let F : Set (W U) := ⋃ j : Fin r', (D j.succ).disk
      have hF : IsClosed F :=
        (isCompact_iUnion fun j : Fin r' => (isCompact_closedBall _ _).image (D j.succ).smooth.continuous).isClosed
      have hKB : (S 0).disk ⊆ B := by rw [hS_disk]; exact (D 0).in_band
      have hKF : Disjoint (S 0).disk F := by
        rw [hS_disk]; exact disjoint_iUnion_right.mpr fun j => hdisj (Fin.succ_ne_zero j).symm
      obtain ⟨O, hO, hSO, hOB, hOF, hOcomp⟩ := exists_compact_support hK hF hB hKB hKF
      have hO_avoid_succ : ∀ j : Fin r', Disjoint (D j.succ).disk (closure O) := fun j =>
        (hOF.mono_right (subset_iUnion _ j)).symm
      refine ⟨mode, 1, S, fun _ => ⟨hp, hk⟩,
        fun i i' h => absurd (Subsingleton.elim i i') h,
        O, hO, fun _ => hSO, subset_closure.trans hOB, fun Res => ?_⟩
      have hInv4' : InvUpTo 4 n Res.tail := invUpTo_four_of_inv123_inv4
        (hInv123 mode n X N hX (invUpTo_three_of_four hInv4X) S hp hk O hO hOcomp hSO Res)
        (hInv4 mode n X N hX (hInv4X.2.2.2.1 (by omega)) S hp hk O hO hSO Res)
      let D' : Fin r' → TransverseInteriorDisk Res.tail Res.neat B :=
        fun j => (D j.succ).transferOffClosure Res.neat Res.outside (hO_avoid_succ j)
      have hdisj' : Pairwise (fun i j => Disjoint (D' i).disk (D' j).disk) := fun i j hij =>
        hdisj (Fin.succ_injective _ |>.ne hij)
      have hloop_avoid : ∀ (j : Fin r') (t : unitInterval), ((D j.succ).boundaryLoop t).val ∉ closure O :=
        fun j t => disjoint_left.mp (hO_avoid_succ j)
          ⟨circlePoint t, sphere_subset_closedBall (circlePoint_mem_sphere t), rfl⟩
      have hgen_cons : GeneratesPi1Normal
          (Fin.cons (siteBoundaryBase (S 0) hp hk) (fun j => (D j.succ).boundaryBase))
          (Fin.cons (siteBoundaryLoop (S 0) hp hk) (fun j => (D j.succ).boundaryLoop)) := by
        refine generatesPi1Normal_of_val_eq (fun i t => ?_) hgen
        refine Fin.cases ?_ (fun _ => rfl) i
        exact (hbdry hp hk t).symm
      have hgen' : GeneratesPi1Normal (fun j => (D' j).boundaryBase) (fun j => (D' j).boundaryLoop) :=
        generatesPi1Normal_of_val_eq (fun _ _ => rfl)
          ((hPi1 mode X N hX S hp hk O hO hSO Res).2 r'
            (fun j => (D j.succ).boundaryBase) (fun j => (D j.succ).boundaryLoop) hloop_avoid hgen_cons)
      have hbud' : diskBudget Res.tail D' = k := by
        have hcomp0 : interiorMeetComps X (D 0) = ∅ := by
          ext C; simp [interiorMeetComps, hempty]
        have hnc_succ : ∀ j : Fin r',
            (interiorMeetComps Res.tail (D' j)).ncard = (interiorMeetComps X (D j.succ)).ncard := by
          intro j
          have hm := interiorMeet_transferOffClosure Res.neat Res.outside (D j.succ) (hO_avoid_succ j)
          simp only [D', interiorMeetComps, hm]
        have hsum : diskBudget Res.tail D' + 1 = diskBudget X D := by
          unfold diskBudget
          rw [Fin.sum_univ_succ, hcomp0, Set.ncard_empty]
          have hs : ∑ j : Fin r', ((interiorMeetComps Res.tail (D' j)).ncard + 1) =
              ∑ j : Fin r', ((interiorMeetComps X (D j.succ)).ncard + 1) :=
            Finset.sum_congr rfl fun j _ => by rw [hnc_succ j]
          rw [hs]; omega
        omega
      exact trade_induction hPeel hPi1 hInv123 hInv4 B hB n k r'
        Res.tail Res.neat Res.closed hInv4' D' hdisj' hgen' hbud'

/-! ## Main reductions `i5GeometryW_of_leaves` and `i5GeometryR2_of_leaves` -/

theorem i5GeometryW_of_leaves (R : OriginalRealization U)
    (hFG : FrontierPi1FGLeaf U)
    (hNull : FiniteFrontierNullHomotopyLeaf R)
    (hApprox : TransverseDiskApproximationLeaf U)
    (hPeel : InnermostDiskPeelingLeaf U)
    (hPi1 : InteriorTwoHandlePi1Leaf U)
    (hInv123 : InteriorTwoHandleInv123Leaf U)
    (hInv4 : InteriorTwoHandleInv4Leaf U) :
    i5GeometryW R := by
  refine ⟨1, ?_⟩
  intro m n _ X N hX hInv4X hdeep h htail
  have hfr_comp : IsCompact (frontier X) := frontier_compact_of_upper_tail R h htail
  obtain ⟨r, base, loop, hgen⟩ := hFG X ⟨N⟩ hfr_comp
  obtain ⟨b, hb, hF⟩ := hNull m h X hX hdeep r base loop
  have hBopen : IsOpen (band R m b) :=
    (isOpen_lt continuous_const R.data.smooth.continuous).inter
      (isOpen_lt R.data.smooth.continuous continuous_const)
  obtain ⟨D, hdisj, hgenD⟩ := hApprox X N hX (band R m b) hBopen r base loop hgen hF
  exact ⟨b, hb, diskBudget X D,
    trade_induction hPeel hPi1 hInv123 hInv4 (band R m b) hBopen n (diskBudget X D) r
      X N hX hInv4X D hdisj hgenD rfl⟩

theorem i5GeometryR2_of_leaves (R : OriginalRealization U)
    (hFG : FrontierPi1FGLeaf U)
    (hNull : FiniteFrontierNullHomotopyLeaf R)
    (hApprox : TransverseDiskApproximationLeaf U)
    (hPeel : InnermostDiskPeelingLeaf U)
    (hPi1 : InteriorTwoHandlePi1Leaf U)
    (hInv123 : InteriorTwoHandleInv123Leaf U)
    (hInv4 : InteriorTwoHandleInv4Leaf U) :
    i5GeometryR2 R :=
  improvementGeometry_mono (seqR2_of_seqW (handleNeatTargetR2_holds .attach) i5Allowed)
    (i5GeometryW_of_leaves R hFG hNull hApprox hPeel hPi1 hInv123 hInv4)

end Poincare4D.H1.Handle.I5C
