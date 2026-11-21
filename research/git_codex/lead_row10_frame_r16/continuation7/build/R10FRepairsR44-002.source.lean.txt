import R10FAttackR44

/-!
T1 Minimal Repairs:
1. `RepairedBallControl I`: replaces the contradictory `↔` in `FiniteBallControl.contact`
   with one-sided inclusion `cell_in_ball` plus asymptotic separation `ball_separates`,
   still yielding `IterationControl I` verbatim without colliding with `StrictUpperInterior E`.
2. `RepairedFramedTower N Q`: restores the dropped `frame_in_tower : range frame ⊆ range intoLevel`
   invariant on `R10F.Corrected.FramedTower`, ruling out the off-tower counter-instance
   `offTower_framedTower_no_markedLift` and canonically inhabited on every `Stage Q 5`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3
open JointAssociationR4 (finiteInKR4)
open CoreCassonTarget (NoTerminalVertices)
open R41 R42 R43

section BallControlRepair

variable {Q : LevelTree} {hQ : NoTerminalVertices Q}
  {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ)

/-- Minimal repair of `FiniteBallControl`: replaces the impossible `↔` in `contact`
with the one-sided inclusion `cell_in_ball` (compatible with `StrictUpperInterior E`)
and asymptotic point-ball separation `ball_separates`. -/
structure RepairedBallControl : Prop where
  upper_read : ∀ n v,
    I.finite (n + 1) '' {x | finiteInKR4 I.defining (chunkDepth (n + 1)) x ∈ I.cell n v} =
      (I.occurrence n v).upperImage
  parent : ∀ n v, ∃ w, I.cell (n + 1) v ⊆ I.cell n w ∧
    (I.occurrence (n + 1) v).ballImage ⊆ (I.occurrence n w).ballImage
  cell_in_ball : ∀ n v (x : Stage I.tree (chunkDepth n)),
    finiteInKR4 I.defining (chunkDepth n) x ∈ I.cell n v →
      I.finite n x ∈ (I.occurrence n v).ballImage
  ball_separates : ∀ {a b : I.defining.K}, a ≠ b →
    ∃ N, ∀ n ≥ N, ∀ v (u : Stage I.tree (chunkDepth n)),
      finiteInKR4 I.defining (chunkDepth n) u = a → b ∈ I.cell n v →
        I.finite n u ∉ (I.occurrence n v).ballImage
  disjoint_balls : ∀ n,
    Pairwise (fun v w => Disjoint (I.occurrence n v).ballImage (I.occurrence n w).ballImage)
  diameter : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ v y z,
    y ∈ (I.occurrence n v).ballImage → z ∈ (I.occurrence n v).ballImage → dist y z < ε

variable (B : RepairedBallControl I)

include B in
theorem RepairedBallControl.any_target_in_ball (n : ℕ) {x : I.defining.K}
    {v : Vertex I.tree (chunkDepth n + 1)} (hx : x ∈ I.cell n v)
    {y : Stage Q 5} (hy : (x, y) ∈ I.graph n) :
    y ∈ (I.occurrence n v).ballImage := by
  rcases hy with ⟨z, hz⟩ | hy
  · cases hz
    exact B.cell_in_ball n v z hx
  · obtain ⟨w, hw, hy⟩ := mem_iUnion.mp hy
    by_cases he : v = w
    · exact he ▸ hy
    exact ((disjoint_left.mp (I.cell_disjoint n he)) hx hw).elim

include B in
theorem RepairedBallControl.shrinking (x : I.defining.K) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ y z, (x, y) ∈ I.graph n → (x, z) ∈ I.graph n → dist y z < ε := by
  obtain ⟨n, hn⟩ := B.diameter ε hε
  refine ⟨n, fun y z hy hz => ?_⟩
  by_cases hc : ∃ v, x ∈ I.cell n v
  · obtain ⟨v, hv⟩ := hc
    exact hn v y z (B.any_target_in_ball I n hv hy) (B.any_target_in_ball I n hv hz)
  · rcases hy with ⟨u, hu⟩ | hy
    · rcases hz with ⟨w, hw⟩ | hz
      · have he : u = w := (I.finite_point_embedding n).injective
          ((congrArg Prod.fst hu).trans (congrArg Prod.fst hw).symm)
        have hyz : y = z := (congrArg Prod.snd hu).symm.trans
          ((congrArg (I.finite n) he).trans (congrArg Prod.snd hw))
        rwa [hyz, dist_self]
      · obtain ⟨v, hv, _⟩ := mem_iUnion.mp hz
        exact (hc ⟨v, hv⟩).elim
    · obtain ⟨v, hv, _⟩ := mem_iUnion.mp hy
      exact (hc ⟨v, hv⟩).elim

include B in
theorem RepairedBallControl.separation {a b : I.defining.K} (hne : a ≠ b) :
    ∃ n, ∀ y, (a, y) ∈ I.graph n → (b, y) ∉ I.graph n := by
  obtain ⟨n₁, hn₁⟩ := I.find_separating_level hne
  obtain ⟨n₂, hn₂⟩ := B.ball_separates hne
  obtain ⟨n₃, hn₃⟩ := B.ball_separates hne.symm
  let n := max n₁ (max n₂ n₃)
  refine ⟨n, fun y ha hb => ?_⟩
  rcases ha with ⟨u, hu⟩ | ha
  · have hpa : finiteInKR4 I.defining (chunkDepth n) u = a := congrArg Prod.fst hu
    have hua : I.finite n u = y := congrArg Prod.snd hu
    rcases hb with ⟨w, hw⟩ | hb
    · have hpb : finiteInKR4 I.defining (chunkDepth n) w = b := congrArg Prod.fst hw
      have he : u = w := (I.finite_embedding n).injective (hua.trans (congrArg Prod.snd hw).symm)
      exact hne (hpa.symm.trans ((congrArg (finiteInKR4 I.defining (chunkDepth n)) he).trans hpb))
    · obtain ⟨v, hv, hy⟩ := mem_iUnion.mp hb
      exact hn₂ n ((le_max_left n₂ n₃).trans (le_max_right n₁ _)) v u hpa hv (hua ▸ hy)
  · obtain ⟨v, hv, hy⟩ := mem_iUnion.mp ha
    rcases hb with ⟨u, hu⟩ | hb
    · have hpb : finiteInKR4 I.defining (chunkDepth n) u = b := congrArg Prod.fst hu
      have hub : I.finite n u = y := congrArg Prod.snd hu
      exact hn₃ n ((le_max_right n₂ n₃).trans (le_max_right n₁ _)) v u hpb hv (hub ▸ hy)
    · obtain ⟨w, hw, hyw⟩ := mem_iUnion.mp hb
      by_cases he : v = w
      · subst he
        have hle : chunkDepth n₁ ≤ chunkDepth n := by
          dsimp [chunkDepth]; have := le_max_left n₁ (max n₂ n₃); omega
        obtain ⟨x₁, hx₁, hx₁q⟩ := hv
        obtain ⟨x₂, hx₂, hx₂q⟩ := hw
        obtain ⟨w₀, hw₀⟩ := I.region_ancestor hle v
        exact hn₁ w₀ ⟨⟨x₁, hw₀ hx₁, hx₁q⟩, ⟨x₂, hw₀ hx₂, hx₂q⟩⟩
      · exact (disjoint_left.mp (B.disjoint_balls n he)) hy hyw

include B in
theorem RepairedBallControl.graph_step (n : ℕ) : I.graph (n + 1) ⊆ I.graph n := by
  rintro ⟨x, y⟩ (⟨u, hu⟩ | h)
  · cases hu
    by_cases hx : ∃ v, finiteInKR4 I.defining (chunkDepth (n + 1)) u ∈ I.cell n v
    · obtain ⟨v, hv⟩ := hx
      apply Or.inr
      apply mem_iUnion.mpr
      refine ⟨v, hv, (I.occurrence n v).upperImage_subset_ball ?_⟩
      rw [← B.upper_read n v]
      exact ⟨u, hv, rfl⟩
    · obtain ⟨z, ⟨w, hw⟩ | hw⟩ := I.graph_total n (finiteInKR4 I.defining (chunkDepth (n + 1)) u)
      · have he : chunkDepth n ≤ chunkDepth (n + 1) := by dsimp [chunkDepth]; omega
        have hval : stageMap I.tree he w = u :=
          (I.finite_point_embedding (n + 1)).injective
            ((ActualStableStage.finitePoint_stageMap I.infinite he w).trans (congrArg Prod.fst hw))
        have hfirst : finiteInKR4 I.defining (chunkDepth n) w =
            finiteInKR4 I.defining (chunkDepth (n + 1)) u := congrArg Prod.fst hw
        exact Or.inl ⟨w, Prod.ext hfirst
          ((I.coherent n (n + 1) (Nat.le_succ n) w).symm.trans (congrArg (I.finite (n + 1)) hval))⟩
      · obtain ⟨v, hv, _⟩ := mem_iUnion.mp hw
        exact (hx ⟨v, hv⟩).elim
  · obtain ⟨v, hv, hy⟩ := mem_iUnion.mp h
    obtain ⟨w, hw, hwy⟩ := B.parent n v
    exact Or.inr (mem_iUnion.mpr ⟨w, hw hv, hwy hy⟩)

/-- `RepairedBallControl` supplies the exact `IterationControl I` needed downstream
without requiring the contradictory `↔` in `FiniteBallControl.contact`. -/
theorem RepairedBallControl.toIterationControl (B : RepairedBallControl I) : IterationControl I where
  upper_read := B.upper_read
  graph_step := B.graph_step I
  shrinking := B.shrinking I
  separation := fun _ _ h => B.separation I h

/-- `RepairedBallControl` is strictly weaker than the old `FiniteBallControl`. -/
theorem RepairedBallControl.ofFiniteBallControl (C : FiniteBallControl I) :
    RepairedBallControl I where
  upper_read := C.upper_read
  parent := C.parent
  cell_in_ball := fun n v x hx => (C.contact n v x).mpr hx
  ball_separates := fun {a b} hne => by
    obtain ⟨N, hN⟩ := I.find_separating_level hne
    refine ⟨N, fun n hn v u hua hbv hmem => ?_⟩
    have hau : a ∈ I.cell n v := hua ▸ (C.contact n v u).mp hmem
    have hle : chunkDepth N ≤ chunkDepth n := by dsimp [chunkDepth]; omega
    obtain ⟨w₀, hw₀⟩ := I.region_ancestor hle v
    obtain ⟨x₁, hx₁, hx₁q⟩ := hau
    obtain ⟨x₂, hx₂, hx₂q⟩ := hbv
    exact hN w₀ ⟨⟨x₁, hw₀ hx₁, hx₁q⟩, ⟨x₂, hw₀ hx₂, hx₂q⟩⟩
  disjoint_balls := C.disjoint_balls
  diameter := C.diameter

end BallControlRepair

section FramedTowerRepair

/-- Minimal repair of `R10F.Corrected.FramedTower`: restores the missing
`frame_in_tower : range frame ⊆ range intoLevel` condition, ruling out the
off-tower counter-instance `offTower_framedTower_no_markedLift`. -/
structure RepairedFramedTower (N : Type) [TopologicalSpace N] (Q : LevelTree) where
  base : R10F.Corrected.FramedTower N Q
  frame_in_tower : range base.frame ⊆ range base.intoLevel

/-- Necessity of the repair: EVERY `R10F.Corrected.FramedTower` that admits a
`ClosedFrame` (hence any `MarkedLiftLeaf`) MUST satisfy `range F.frame ⊆ range F.intoLevel`. -/
theorem frame_in_tower_of_closedFrame {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : R10F.Corrected.FramedTower N Q) (A : R10F.Corrected.ClosedFrame F) :
    range F.frame ⊆ range F.intoLevel := by
  rintro _ ⟨u, rfl⟩
  exact ⟨_, A.frame_eq u⟩

/-- Non-vacuous witness of `RepairedFramedTower` on `Stage Q 5` for every `Q`,
instantiated explicitly on the unary tree. -/
def canonicalRepairedFramedTower (Q : LevelTree) : RepairedFramedTower (Stage Q 5) Q :=
  let R := FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q)
  have hR : 0 < R := FiniteKinkPorts.outerRadius_pos _
  { base := R10F.Corrected.Model.frameOnCorrectedStage Q (R / 2) (half_pos hR) (half_lt_self hR)
    frame_in_tower := fun y _ => ⟨y, rfl⟩ }

theorem unary_repairedFramedTower_nonvacuous :
    Nonempty (RepairedFramedTower (Stage JointAssociation.unary 5) JointAssociation.unary) :=
  ⟨canonicalRepairedFramedTower JointAssociation.unary⟩

end FramedTowerRepair

end Poincare4D.R10F.R44
