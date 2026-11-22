import R10FIteration

/-! The shrinking and separation of the source graphs follow from the
finite cap geometry and the marked occurrences of engulfed upper components. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3
open JointAssociationR4 (finiteInKR4)
open CorrectedPresentation (definingDataQuotientComparison definingDataQuotientComparison_q
  quotientMap_eq_iff relation_iff definingData_relation_eq)

variable {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ)

/-- The exact upper-carrier read, nesting, separation and diameter data at
each finite step. No compact map occurs in these hypotheses. -/
structure FiniteBallControl : Prop where
  upper_read : ∀ n v,
    I.finite (n+1) '' {x | finiteInKR4 I.defining (chunkDepth (n+1)) x ∈ I.cell n v} =
      (I.occurrence n v).upperImage
  parent : ∀ n v, ∃ w, I.cell (n+1) v ⊆ I.cell n w ∧
    (I.occurrence (n+1) v).ballImage ⊆ (I.occurrence n w).ballImage
  contact : ∀ n v (x : Stage I.tree (chunkDepth n)),
    I.finite n x ∈ (I.occurrence n v).ballImage ↔ finiteInKR4 I.defining (chunkDepth n) x ∈ I.cell n v
  disjoint_balls : ∀ n, Pairwise (fun v w => Disjoint (I.occurrence n v).ballImage (I.occurrence n w).ballImage)
  diameter : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ v y z,
    y ∈ (I.occurrence n v).ballImage → z ∈ (I.occurrence n v).ballImage → dist y z < ε

theorem IterationData.quotient_eq_iff (a b : FullHandle I.tree) :
    I.defining.q a = I.defining.q b ↔ I.defining.relation a b := by
  let e := definingDataQuotientComparison I.defining rfl
  constructor
  · intro h
    have he := congrArg e h
    change CorrectedPresentation.quotientMap I.tree a = CorrectedPresentation.quotientMap I.tree b at he
    rw [definingData_relation_eq I.defining rfl]
    exact (relation_iff I.tree a b).mp ((quotientMap_eq_iff I.tree a b).mp he)
  · exact Quot.sound

theorem IterationData.in_region_of_q (n : ℕ) (v : Vertex I.tree (n+1)) {a b : FullHandle I.tree}
    (ha : a ∈ I.defining.region n v) (h : I.defining.q a = I.defining.q b) :
    b ∈ I.defining.region n v := by
  rcases (I.quotient_eq_iff a b).mp h with rfl | hrel
  · exact ha
  obtain ⟨w,haw,hbw⟩ := hrel n
  by_cases hv : v = w
  · exact hv ▸ hbw
  exact ((disjoint_left.mp (I.defining.disjoint n hv)) ha haw).elim

theorem IterationData.cell_disjoint (n : ℕ) : Pairwise (fun v w => Disjoint (I.cell n v) (I.cell n w)) := by
  intro v w hne
  rw [disjoint_left]
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hq⟩
  exact (disjoint_left.mp (I.defining.disjoint (chunkDepth n) hne))
    ha (I.in_region_of_q (chunkDepth n) w hb hq)

theorem IterationData.region_ancestor {j k : ℕ} (h : j ≤ k) (v : Vertex I.tree (k+1)) :
    ∃ w : Vertex I.tree (j+1), I.defining.region k v ⊆ I.defining.region j w := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨v, subset_rfl⟩
  | succ k h ih =>
    obtain ⟨w, hw⟩ := ih (I.tree.children (k+1) v).1
    exact ⟨w, (I.defining.nested k v).trans (interior_subset.trans hw)⟩

theorem IterationData.find_separating_level {a b : I.defining.K} (h : a ≠ b) :
    ∃ n, ∀ v, ¬(a ∈ I.cell n v ∧ b ∈ I.cell n v) := by
  induction a using Quot.ind with
  | _ a =>
    induction b using Quot.ind with
    | _ b =>
      change I.defining.q a ≠ I.defining.q b at h
      have hne : ¬∀ j, ∃ v, a ∈ I.defining.region j v ∧ b ∈ I.defining.region j v :=
        fun hrel => h (Quot.sound (Or.inr hrel))
      push Not at hne
      obtain ⟨j,hj⟩ := hne
      refine ⟨j, ?_⟩
      rintro v ⟨⟨a',ha',haq⟩,⟨b',hb',hbq⟩⟩
      have hjk : j ≤ chunkDepth j := by dsimp [chunkDepth]; omega
      obtain ⟨w, hw⟩ := I.region_ancestor hjk v
      exact hj w (hw (I.in_region_of_q (chunkDepth j) v ha' haq))
        (hw (I.in_region_of_q (chunkDepth j) v hb' hbq))

theorem IterationData.finite_point_embedding (n : ℕ) :
    IsEmbedding (finiteInKR4 I.defining (chunkDepth n)) :=
  R4NonVacuity.explicit_finiteInKR4_embedding I.tree I.infinite (chunkDepth n)

variable (B : FiniteBallControl I)

include B in
theorem FiniteBallControl.any_target_in_ball (n : ℕ) {x : I.defining.K}
    {v : Vertex I.tree (chunkDepth n + 1)} (hx : x ∈ I.cell n v)
    {y : Stage Q 5} (hy : (x,y) ∈ I.graph n) :
    y ∈ (I.occurrence n v).ballImage := by
  rcases hy with ⟨z,hz⟩ | hy
  · cases hz
    exact (B.contact n v z).mpr hx
  · obtain ⟨w,hw,hy⟩ := mem_iUnion.mp hy
    by_cases he : v = w
    · exact he ▸ hy
    exact ((disjoint_left.mp (I.cell_disjoint n he)) hx hw).elim

include B in
theorem FiniteBallControl.shrinking (x : I.defining.K) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ y z, (x,y) ∈ I.graph n → (x,z) ∈ I.graph n → dist y z < ε := by
  obtain ⟨n,hn⟩ := B.diameter ε hε
  refine ⟨n, fun y z hy hz => ?_⟩
  by_cases hc : ∃ v, x ∈ I.cell n v
  · obtain ⟨v,hv⟩ := hc
    exact hn v y z (FiniteBallControl.any_target_in_ball I B n hv hy)
      (FiniteBallControl.any_target_in_ball I B n hv hz)
  · rcases hy with ⟨u,hu⟩ | hy
    · rcases hz with ⟨w,hw⟩ | hz
      · have he : u = w := (I.finite_point_embedding n).injective
          ((congrArg Prod.fst hu).trans (congrArg Prod.fst hw).symm)
        have hyz : y = z := (congrArg Prod.snd hu).symm.trans
          ((congrArg (I.finite n) he).trans (congrArg Prod.snd hw))
        rwa [hyz,dist_self]
      · obtain ⟨v,hv,_⟩ := mem_iUnion.mp hz
        exact (hc ⟨v,hv⟩).elim
    · obtain ⟨v,hv,_⟩ := mem_iUnion.mp hy
      exact (hc ⟨v,hv⟩).elim

include B in
theorem FiniteBallControl.separation {a b : I.defining.K} (hne : a ≠ b) :
    ∃ n, ∀ y, (a,y) ∈ I.graph n → (b,y) ∉ I.graph n := by
  obtain ⟨n,hn⟩ := I.find_separating_level hne
  refine ⟨n, fun y ha hb => ?_⟩
  rcases ha with ⟨u,hu⟩ | ha
  · have hpa : finiteInKR4 I.defining (chunkDepth n) u = a := congrArg Prod.fst hu
    have hua : I.finite n u = y := congrArg Prod.snd hu
    rcases hb with ⟨w,hw⟩ | hb
    · obtain hpb := congrArg Prod.fst hw
      have he : u = w := (I.finite_embedding n).injective (hua.trans (congrArg Prod.snd hw).symm)
      exact hne (hpa.symm.trans ((congrArg (finiteInKR4 I.defining (chunkDepth n)) he).trans hpb))
    · obtain ⟨v,hv,hy⟩ := mem_iUnion.mp hb
      exact hn v ⟨hpa ▸ (B.contact n v u).mp (hua.symm ▸ hy),hv⟩
  · obtain ⟨v,hv,hy⟩ := mem_iUnion.mp ha
    rcases hb with ⟨u,hu⟩ | hb
    · have hpb : finiteInKR4 I.defining (chunkDepth n) u = b := congrArg Prod.fst hu
      have hub : I.finite n u = y := congrArg Prod.snd hu
      exact hn v ⟨hv,hpb ▸ (B.contact n v u).mp (hub.symm ▸ hy)⟩
    · obtain ⟨w,hw,hyw⟩ := mem_iUnion.mp hb
      by_cases he : v = w
      · exact hn v ⟨hv, he ▸ hw⟩
      exact (disjoint_left.mp (B.disjoint_balls n he)) hy hyw

include B in
theorem FiniteBallControl.graph_step (n : ℕ) : I.graph (n+1) ⊆ I.graph n := by
  rintro ⟨x,y⟩ (⟨u, hu⟩ | h)
  · cases hu
    by_cases hx : ∃ v, finiteInKR4 I.defining (chunkDepth (n+1)) u ∈ I.cell n v
    · obtain ⟨v,hv⟩ := hx
      apply Or.inr
      apply mem_iUnion.mpr
      refine ⟨v, ?_⟩
      refine ⟨hv, (I.occurrence n v).upperImage_subset_ball ?_⟩
      rw [← B.upper_read n v]
      exact ⟨u,hv,rfl⟩
    · obtain ⟨z,⟨w,hw⟩ | hw⟩ := I.graph_total n (finiteInKR4 I.defining (chunkDepth (n+1)) u)
      · have he : chunkDepth n ≤ chunkDepth (n+1) := by dsimp [chunkDepth]; omega
        have hval : stageMap I.tree he w = u :=
          (I.finite_point_embedding (n+1)).injective
            ((ActualStableStage.finitePoint_stageMap I.infinite he w).trans (congrArg Prod.fst hw))
        have hfirst : finiteInKR4 I.defining (chunkDepth n) w =
            finiteInKR4 I.defining (chunkDepth (n+1)) u := congrArg Prod.fst hw
        exact Or.inl ⟨w, Prod.ext hfirst
          ((I.coherent n (n+1) (Nat.le_succ n) w).symm.trans (congrArg (I.finite (n+1)) hval))⟩
      · obtain ⟨v,hv,_⟩ := mem_iUnion.mp hw
        exact (hx ⟨v,hv⟩).elim
  · obtain ⟨v,hv,hy⟩ := mem_iUnion.mp h
    obtain ⟨w,hw,hwy⟩ := B.parent n v
    exact Or.inr (mem_iUnion.mpr ⟨w, hw hv, hwy hy⟩)

include B in
theorem FiniteBallControl.toIterationControl : IterationControl I where
  upper_read := B.upper_read
  graph_step := B.graph_step
  shrinking := B.shrinking
  separation := fun _ _ h => FiniteBallControl.separation I B h

structure FiniteBallIterationLeaf (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    (Q : LevelTree) (hQ : CoreCassonTarget.NoTerminalVertices Q) where
  selected : IterationData P E Q hQ
  control : FiniteBallControl selected

theorem FiniteBallIterationLeaf.selected_control (J : FiniteBallIterationLeaf P E Q hQ) :
    IterationControl J.selected :=
  FiniteBallControl.toIterationControl J.selected J.control

end Poincare4D.R10F.R41
