import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04C_Pass2BClose4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_04A_Pass2AGAClear4D

set_option maxSynthPendingDepth 3


set_option maxHeartbeats 2500000

noncomputable section

noncomputable section

namespace Poincare4DModern.Core.CdxAstraV3B
open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop Sub32Asm
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))

abbrev Label (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :=
  Σ k : Qv.Q.S.κ, Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus

abbrev boundary (x : Label S1) :=
  Sum.elim (S1.T x.1).stage.toThickened.basisA (S1.T x.1).stage.toThickened.basisB x.2

def grope (x : Label S1) : SmoothModelGrope4D (boundary x) 1 :=
  match x with
  | ⟨k, Sum.inl j⟩ => S2.GA k j
  | ⟨k, Sum.inr j⟩ => S2.GB k j

abbrev body (x : Label S1) : Set M :=
  Sum.elim (fun j => (S2.GA x.1 j).bodyCarrier) (fun j => (S2.GB x.1 j).bodyCarrier) x.2

private lemma thick_eq_body (x : Label S1) : (grope S2 x).stage.toThickened.thickening = body S2 x := by
  rcases x with ⟨l, j | j⟩
  · exact (bdyV2_height1_bodyCarrier_eq (S2.GA l j)).symm
  · exact (bdyV2_height1_bodyCarrier_eq (S2.GB l j)).symm

def Near (p : M) (x : Label S1) : Prop :=
  (body S2 x ∩ {y | dist (r p) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p)}).Nonempty

def far (p : M) : Set M :=
  ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
    let B := if isB then (S2.GB l j).bodyCarrier else (S2.GA l j).bodyCarrier
    if (B ∩ {y | dist (r p) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p)}).Nonempty
    then ∅ else B

private theorem far_eq (p : M) : far S2 p = ⋃ (x : Label S1) (_ : ¬ Near S2 p x), body S2 x := by
  ext y; constructor
  · intro hy
    rcases Set.mem_iUnion.mp hy with ⟨l, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨j, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨s, hy⟩
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte] at hy
      split_ifs at hy with hn
      · exact hy.elim
      · exact Set.mem_iUnion₂.mpr ⟨⟨l, .inl j⟩, hn, hy⟩
    · simp only [↓reduceIte] at hy
      split_ifs at hy with hn
      · exact hy.elim
      · exact Set.mem_iUnion₂.mpr ⟨⟨l, .inr j⟩, hn, hy⟩
  · intro hy
    rcases Set.mem_iUnion₂.mp hy with ⟨⟨l, j | j⟩, hn, hb⟩
    · exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
        ⟨false, by
          change y ∈ (if Near S2 p ⟨l, .inl j⟩ then ∅ else (S2.GA l j).bodyCarrier)
          rw [ite_eq_right hn]
          exact hb⟩⟩⟩
    · exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
        ⟨true, by
          change y ∈ (if Near S2 p ⟨l, .inr j⟩ then ∅ else (S2.GB l j).bodyCarrier)
          rw [ite_eq_right hn]
          exact hb⟩⟩⟩

abbrev keep (p : M) : Set M :=
  v0Stage4Obs_noCapBdy Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪ far S2 p

/-- Finite, disjoint, mixed A/B stage enumeration. The remaining stages belong to the
closed keep-set of Pass 1. -/
structure NearFamilyData {X A : Type} [TopologicalSpace X]
    (selected : A → Prop) (thick boundaryImage : A → Set X) (fixed all : Set X) where
  n : ℕ
  idx : Fin n → A
  near : ∀ a : Fin n, selected (idx a)
  pairwise : Pairwise fun a b : Fin n => Disjoint (thick (idx a)) (thick (idx b))
  cover : fixed ∪ (⋃ a : Fin n, thick (idx a)) = all
  keep_closed : IsClosed fixed
  boundary_sub : ∀ a : Fin n, boundaryImage (idx a) ⊆ fixed
  open_disj : ∀ a : Fin n, Disjoint (thick (idx a) \ boundaryImage (idx a)) fixed

abbrev NearFamily (p : M) :=
  NearFamilyData (Near (Qv := Qv) (hLift := hLift) (S1 := S1) (η_fill := η_fill) S2 p)
    (fun x : Label (η_fill := η_fill) S1 =>
      (grope (Qv := Qv) (hLift := hLift) (S1 := S1) (η_fill := η_fill) S2 x).stage.toThickened.thickening)
    (fun x : Label (η_fill := η_fill) S1 =>
      Set.range (boundary (Qv := Qv) (hLift := hLift) (S1 := S1) (η_fill := η_fill) x).map)
    (keep (Qv := Qv) (hLift := hLift) (S1 := S1) (η_fill := η_fill) S2 p)
    (s32cStage1Obstacle Qv hLift S1 S2)

theorem nearFamily_exists (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2) (p : M) :
    Nonempty (NearFamily S2 p) := by
  classical
  have hR := (extra05_r2WhitRadius η_fill).pos (r p)
  have hlfin := s32c_finite_stage1_stage2_in_shell Qv hLift S1 S2 p
  have hfin : {x : Label S1 | Near S2 p x}.Finite := by
    refine (hlfin.biUnion fun l _ =>
      (Set.finite_univ : (Set.univ : Set
        (Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus)).Finite).image
        (fun j => (⟨l, j⟩ : Label S1))).subset ?_
    rintro ⟨l, j⟩ ⟨y, hy, hs⟩
    refine Set.mem_iUnion₂.mpr ⟨l, ⟨y, ?_, by
      change dist (r p) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p) at hs
      change dist (r p) (r y) ≤ (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p)
      linarith⟩, j, trivial, rfl⟩
    rcases j with ja | jb
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨ja, hy⟩))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨jb, hy⟩)
  let e := hfin.toFinset.equivFin
  let idx := fun a : Fin hfin.toFinset.card => (e.symm a).1
  have hnear : ∀ a, Near S2 p (idx a) := fun a => hfin.mem_toFinset.mp (e.symm a).2
  have hinj : Injective idx := fun _ _ h => e.symm.injective (Subtype.ext h)
  have hUnion : (⋃ a, body S2 (idx a)) = ⋃ (x : Label S1) (_ : Near S2 p x), body S2 x := by
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion₂.mpr ⟨idx a, hnear a, ha⟩
    · intro hy
      obtain ⟨x, hx, hb⟩ := Set.mem_iUnion₂.mp hy
      let v : hfin.toFinset := ⟨x, hfin.mem_toFinset.mpr hx⟩
      exact Set.mem_iUnion.mpr ⟨e v, by simpa [idx, v] using hb⟩
  have hall : (⋃ x : Label S1, body S2 x) = ⋃ l : Qv.Q.S.κ,
      (⋃ j, (S2.GA l j).bodyCarrier) ∪ (⋃ j, (S2.GB l j).bodyCarrier) := by
    ext y
    constructor
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨⟨l, j | j⟩, h⟩
      · exact Set.mem_iUnion.mpr ⟨l, Or.inl (Set.mem_iUnion.mpr ⟨j, h⟩)⟩
      · exact Set.mem_iUnion.mpr ⟨l, Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)⟩
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨l, ha | hb⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨⟨l, .inl j⟩, hj⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨⟨l, .inr j⟩, hj⟩
  have hdiv : far S2 p ∪ (⋃ a, body S2 (idx a)) = ⋃ x, body S2 x := by
    rw [far_eq, hUnion]
    ext y
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨x, _, hx⟩ | ⟨x, _, hx⟩) <;> exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩
      by_cases hn : Near S2 p x
      · exact Or.inr ⟨x, hn, hx⟩
      · exact Or.inl ⟨x, hn, hx⟩
  refine ⟨⟨_, idx, hnear, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b hab
    simpa only [thick_eq_body] using S2.branchBodiesDisjoint_global (hinj.ne hab)
  · simp only [keep, thick_eq_body, s32cStage1Obstacle]
    rw [Set.union_assoc (v0Stage4Obs_noCapBdy Qv ∪ _) (far S2 p), hdiv, hall]
  · exact ((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union
      ((sub32_s1_lf Qv hLift S1 S2).isClosed_iUnion fun l =>
        (S1.T l).stage.toThickened.isCompact_thickening.isClosed)).union
      (sub32_K_S2_far_isClosed Qv hLift S1 S2 p)
  · intro a y hy
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(idx a).1, ?_⟩))
    generalize idx a = x at hy ⊢
    rcases x with ⟨l, j | j⟩
    · exact (S1.T l).stage.toThickened.basisA_subset j hy
    · exact (S1.T l).stage.toThickened.basisB_subset j hy
  · intro a
    rw [thick_eq_body, Set.disjoint_left]
    rintro y ⟨hb, hn⟩ ((hobs | hs) | hf)
    · generalize idx a = x at hb
      rcases x with ⟨l,j | j⟩
      · exact Set.disjoint_left.mp (sub32_GA_avoid_v0Obs_noCapBdy Qv hLift S1 S2 W l j) hb hobs
      · exact Set.disjoint_left.mp (sub32_GB_avoid_v0Obs_noCapBdy Qv hLift S1 S2 W l j) hb hobs
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hs
      generalize idx a = x at hb hn
      rcases x with ⟨l,j⟩
      by_cases h : l = m
      · subst m
        rcases j with j | j
        · exact hn (S2.seamA l j ▸ ⟨hb, hm⟩)
        · exact hn (S2.seamB l j ▸ ⟨hb, hm⟩)
      · exact Set.disjoint_left.mp (S2.branchBodyDisjointForeignStage1 l m h j) hb hm
    · rw [far_eq] at hf
      obtain ⟨x, hfar, hx⟩ := Set.mem_iUnion₂.mp hf
      exact Set.disjoint_left.mp (S2.branchBodiesDisjoint_global (show idx a ≠ x from
        fun he => hfar (he ▸ hnear a))) hb hx

#print axioms nearFamily_exists

end Poincare4DModern.Core.CdxAstraV3B
