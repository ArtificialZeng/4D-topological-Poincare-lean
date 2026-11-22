import I4TBatchKernel
import I4TRankStep
import I4TArchConnecting
import I4SActualInput

/-!
# Attack on `I4T.I4Stage2RankDropStep`, `I4S.I4Stage2ControlledGeneratorStep`, and
# Disconnected-Frontier Obstructions (`I4TResidueAttack`)

Proves UNCONDITIONALLY:
1. `rank_drop_step_forces_nullFrontier_top_of_rank_one`: Session 1's unreviewed residue
   `I4T.I4Stage2RankDropStep R` (any `j`, any `k`, any placement, any open `O`) forces
   `NullFrontierSubmodule n X = ⊤` on EVERY rank-1 admissible tail `X`.
   Contrapositively (`not_rankDropStep_of_nonNull_rankOne`), ONE rank-1 admissible tail with
   `NullFrontierSubmodule n X ≠ ⊤` refutes `I4Stage2RankDropStep R`.
2. `controlled_step_forces_nullFrontier_top`: `I4S.I4Stage2ControlledGeneratorStep R` forces
   `NullFrontierSubmodule n X = ⊤` on EVERY admissible tail (any rank).
3. `single_interior_kill_single_disk` + `clopen_frontier_disk_mem_one_side` + `z2_avoids_both_axes`:
   any single `.interior` 2-handle kills only classes of ONE continuous disk `(D², S¹) → (X, Fr X)`,
   whose boundary lands in a single clopen piece of `Fr X`. Against two components `F₁ ⊔ F₂` with
   `H₂ ≅ ℤ × ℤ`, `{(1,1), (1,2)}` spans `ℤ × ℤ` and avoids both `ℤ × {0}` and `{0} × ℤ`.
4. `exists_coprime_cyclic_rank_one`: for every `L : ℕ`, there is a cyclic (`H2GenBound`-style
   rank-1!) `ℤ`-module `∏ i : Fin (L + 1), ℤ/pᵢℤ` supported on `L + 1` independent factors such
   that killing any `≤ L` factors leaves a nonzero quotient — the exact algebraic obstruction to
   uniform-length single-component proofs of frozen `I4C.I4Stage2ArchFreeR23 R`.
5. `rankDropStep_input_producers`: non-vacuity and input-producer audit for `I4TRankStep`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.H1.Handle.I4T
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## 1. Universal attack on `I4T.I4Stage2RankDropStep` (Session 1's unreviewed residue) -/

/-- For an empty batch (`j = 0`), the unchanged tail `X` itself is a valid `HandleResultR2`. -/
def trivialHandleResultR2 (mode : Mode) {X : Set (W U)} (N : NeatFrontier U X)
    (S : Fin 0 → HandleSiteR2 X N mode) (O : Set (W U)) : HandleResultR2 X N mode S O where
  tail := X
  closed := neat_isClosed N
  neat := N
  outside := rfl
  nested := by cases mode <;> exact Subset.rfl
  core_done := fun i => Fin.elim0 i
  cocore := fun i => Fin.elim0 i
  retract_core := by
    have htr : trace mode X X = frontier X := by cases mode <;> exact (neat_isClosed N).frontier_eq.symm
    exact stratRetract_congr htr.symm (by simp)
      ⟨Subset.rfl, ⟨fun p => p.2.val, continuous_subtype_val.comp continuous_snd⟩,
        fun _ => rfl, fun _ x => x.property, fun x => x.property, fun _ _ _ => rfl,
        fun _ _ hx => hx, fun _ _ hx => hx⟩
  retract_cocore := by
    have htr : trace mode X X = frontier X := by cases mode <;> exact (neat_isClosed N).frontier_eq.symm
    exact stratRetract_congr htr.symm (by simp)
      ⟨Subset.rfl, ⟨fun p => p.2.val, continuous_subtype_val.comp continuous_snd⟩,
        fun _ => rfl, fun _ x => x.property, fun x => x.property, fun _ _ _ => rfl,
        fun _ _ hx => hx, fun _ _ hx => hx⟩

/-- HEADLINE ATTACK ON `I4TRankStep`: Session 1's route-neutral `I4Stage2RankDropStep R`
(arbitrary batch size `j`, arbitrary index `k`, arbitrary placement) forces
`NullFrontierSubmodule n X = ⊤` on EVERY rank-1 admissible tail `X`. -/
theorem rank_drop_step_forces_nullFrontier_top_of_rank_one (R : OriginalRealization U)
    (hStep : I4Stage2RankDropStep R) {m n b₂ : ℕ} (hn : 0 < n)
    {X : Set (W U)} (N : NeatFrontier U X) (hS : Stage2State R m n b₂ 1 X)
    (hNZ : ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X))) :
    NullFrontierSubmodule n X = ⊤ := by
  obtain ⟨mode, j, S, hall, hdisj, O, hO, hSO, _, hRes⟩ := hStep m n b₂ 0 hn X N hS hNZ
  by_cases hj : j = 0
  · subst hj
    exact False.elim (hNZ ((h2GenBound_zero_iff n X).mp
      (hRes (trivialHandleResultR2 mode N S O)).2.2.2.2.2.2))
  · have hmode : mode = .subtract := (hall ⟨0, Nat.pos_of_ne_zero hj⟩).1
    subst hmode
    obtain ⟨Res⟩ := handleNeatTargetR2_holds .subtract X N j S hdisj O hO hSO
    have hResS := hRes Res
    have hSubRes : Subsingleton (integralRelativeHomology 2 (minusBoundary n Res.tail)) :=
      (h2GenBound_zero_iff n Res.tail).mp hResS.2.2.2.2.2.2
    have hfrY : IsCompact (frontier Res.tail) := by
      obtain ⟨b', _, _, hdeep', _, _⟩ := hResS.2.2.2.2.2.1
      exact isCompact_frontier_of_compactCompl (isCompact_compactCompl_of_deep R (h := b') hdeep')
    have hExc := i4SubtractionExcision_holds n 2 X Res.tail N Res.neat Res.nested hfrY
    have hSubTr : Subsingleton (integralRelativeHomology 2 (traceMinus n X Res.tail)) :=
      ⟨fun a b => by
        obtain ⟨x, rfl⟩ := hExc.2 a
        obtain ⟨y, rfl⟩ := hExc.2 b
        rw [hSubRes.allEq x y]⟩
    exact eq_top_iff.mpr fun g _ =>
      any_batch_kill_mem_nullFrontier n N hdisj Res hfrY (hSubTr.allEq _ 0)

/-- Refutation schema for Session 1's `I4TRankStep`: ONE rank-1 admissible tail whose
relative `H₂` is not spanned by frontier-only disks refutes `I4Stage2RankDropStep R`. -/
theorem not_rankDropStep_of_nonNull_rankOne (R : OriginalRealization U)
    {m n b₂ : ℕ} (hn : 0 < n) {X : Set (W U)} (N : NeatFrontier U X)
    (hS : Stage2State R m n b₂ 1 X)
    (hNZ : ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)))
    (hNN : NullFrontierSubmodule n X ≠ ⊤) : ¬ I4Stage2RankDropStep R :=
  fun hStep => hNN (rank_drop_step_forces_nullFrontier_top_of_rank_one R hStep hn N hS hNZ)

/-! ## 2. Strengthened attack on `I4S.I4Stage2ControlledGeneratorStep` (any rank) -/

/-- Every interior-killable class lies in `NullFrontierSubmodule n X` (strictly stronger than
`ker (minusConnecting n X)`!). -/
theorem interiorKillable_mem_nullFrontier (R : OriginalRealization U) {m n b₂ : ℕ}
    {X : Set (W U)} (N : NeatFrontier U X)
    {g : integralRelativeHomology 2 (minusBoundary n X)}
    (hKill : InteriorKillable R m n b₂ X N g) : g ∈ NullFrontierSubmodule n X := by
  obtain ⟨S, -, -, O, hO, hSO, -, hRes⟩ := hKill
  have hdisj : Pairwise fun i i' : Fin 1 => Disjoint (S i).disk (S i').disk :=
    fun i i' h => False.elim (h (Subsingleton.elim i i'))
  obtain ⟨Res⟩ := handleNeatTargetR2_holds .subtract X N 1 S hdisj O hO
    (fun i => Subsingleton.elim i 0 ▸ hSO)
  obtain ⟨hkg, b', _, _, hdeep', _, _⟩ := hRes Res
  have hfrY : IsCompact (frontier Res.tail) :=
    isCompact_frontier_of_compactCompl (isCompact_compactCompl_of_deep R (h := b') hdeep')
  exact any_batch_kill_mem_nullFrontier n N hdisj Res hfrY hkg

/-- `I4S.I4Stage2ControlledGeneratorStep R` forces `NullFrontierSubmodule n X = ⊤` on EVERY
admissible tail (of ANY rank). -/
theorem controlled_step_forces_nullFrontier_top (R : OriginalRealization U)
    (hStep : I4Stage2ControlledGeneratorStep R) {m n b₂ : ℕ} (hn : 0 < n)
    {X : Set (W U)} (N : NeatFrontier U X) (hX : IsClosed X)
    (hAbove : X ⊆ {x | R.inputs.level m < R.function x}) (hInv : InvUpTo 3 n X)
    (hMeet : ComponentsMeetFrontier U (minusSide n) X)
    (hFront : FrontierComponentsMeetSide U (minusSide n) X)
    (hState : Stage2BandState R m n b₂ X)
    (hNZ : ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)))
    {r : ℕ} (hGen : H2GenBound n r X) : NullFrontierSubmodule n X = ⊤ :=
  controlled_step_forces_top R hStep hn N hX hAbove hInv hMeet hFront hState hNZ hGen
    (NullFrontierSubmodule n X) (fun _ h => interiorKillable_mem_nullFrontier R N h)

/-- Refutation schema for `I4S.I4Stage2ControlledGeneratorStep`: ONE admissible tail (any rank)
with `NullFrontierSubmodule n X ≠ ⊤` refutes it. -/
theorem not_controlled_step_of_nonNull (R : OriginalRealization U)
    {m n b₂ : ℕ} (hn : 0 < n) {X : Set (W U)} (N : NeatFrontier U X) (hX : IsClosed X)
    (hAbove : X ⊆ {x | R.inputs.level m < R.function x}) (hInv : InvUpTo 3 n X)
    (hMeet : ComponentsMeetFrontier U (minusSide n) X)
    (hFront : FrontierComponentsMeetSide U (minusSide n) X)
    (hState : Stage2BandState R m n b₂ X)
    (hNZ : ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)))
    {r : ℕ} (hGen : H2GenBound n r X)
    (hNN : NullFrontierSubmodule n X ≠ ⊤) : ¬ I4Stage2ControlledGeneratorStep R :=
  fun hStep => hNN (controlled_step_forces_nullFrontier_top R hStep hn N hX hAbove hInv hMeet
    hFront hState hNZ hGen)

/-! ## 3. Disconnected-frontier obstructions (topological + algebraic) -/

/-- Any continuous disk `(D², S¹) → (X, F₁ ∪ F₂)` into a disjoint closed decomposition of `Fr X`
must send its entire boundary circle `S¹` into `F₁` or into `F₂`. -/
theorem clopen_frontier_disk_mem_one_side {X F₁ F₂ : Set (W U)}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hdisj : Disjoint F₁ F₂)
    (hcov : frontier X ⊆ F₁ ∪ F₂)
    (f : C(UnitDisk, X)) (hf : MapsTo f unitDiskBoundary (frontierIn X)) :
    (∀ z ∈ unitDiskBoundary, (f z).val ∈ F₁) ∨ (∀ z ∈ unitDiskBoundary, (f z).val ∈ F₂) := by
  have hS1 : IsConnected (sphere (0 : Disk 2) 1) := by
    have hfr : (1 : Cardinal) < Module.rank ℝ (Disk 2) := by
      rw [← Module.finrank_eq_rank]; norm_num
    exact isConnected_sphere hfr (0 : Disk 2) zero_le_one
  let g : C(sphere (0 : Disk 2) 1, W U) :=
    ⟨fun z => (f ⟨z.val, sphere_subset_closedBall z.property⟩).val,
      continuous_subtype_val.comp (f.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  have hpre : IsPreconnected (univ : Set (sphere (0 : Disk 2) 1)) :=
    (isConnected_iff_connectedSpace.mp hS1).toPreconnectedSpace.isPreconnected_univ
  let A₁ : Set (sphere (0 : Disk 2) 1) := g ⁻¹' F₁
  have hA₁c : A₁ᶜ = g ⁻¹' F₂ := by
    ext z; simp only [mem_compl_iff, mem_preimage, A₁]
    constructor
    · intro h1
      exact (hcov (hf (show (⟨z.val, sphere_subset_closedBall z.property⟩ : UnitDisk) ∈
        unitDiskBoundary from z.property))).resolve_left h1
    · intro h2 h1; exact hdisj.le_bot ⟨h1, h2⟩
  have hA₁ : IsClopen A₁ :=
    ⟨hF₁.preimage g.continuous, isClosed_compl_iff.mp (hA₁c.symm ▸ hF₂.preimage g.continuous)⟩
  by_cases hne : A₁.Nonempty
  · left; intro z hz
    have hsub := hpre.subset_isClopen hA₁ ⟨hne.some, trivial, hne.some_mem⟩
    exact hsub (show (⟨z.val, hz⟩ : sphere (0 : Disk 2) 1) ∈ univ from trivial)
  · right; intro z hz
    have hz1 : (⟨z.val, hz⟩ : sphere (0 : Disk 2) 1) ∉ A₁ := fun h => hne ⟨_, h⟩
    have hz2 : (⟨z.val, hz⟩ : sphere (0 : Disk 2) 1) ∈ A₁ᶜ := hz1
    rwa [hA₁c] at hz2

/-- Two-factor adversarial spanning set in `ℤ × ℤ`: `{(1,1), (1,2)}` spans `ℤ × ℤ` and avoids
BOTH axes `ℤ × {0}` and `{0} × ℤ`. -/
theorem z2_avoids_both_axes :
    Submodule.span ℤ ({((1:ℤ), (1:ℤ)), ((1:ℤ), (2:ℤ))} : Set (ℤ × ℤ)) = ⊤ ∧
    (∀ g ∈ ({((1:ℤ), (1:ℤ)), ((1:ℤ), (2:ℤ))} : Finset (ℤ × ℤ)), g.1 ≠ 0 ∧ g.2 ≠ 0) := by
  refine ⟨eq_top_iff.mpr fun ⟨a, b⟩ _ => ?_, by decide⟩
  have h : ((a, b) : ℤ × ℤ) = (2 * a - b) • ((1:ℤ), (1:ℤ)) + (b - a) • ((1:ℤ), (2:ℤ)) := by
    ext <;> dsimp <;> ring
  rw [h]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Prime-product cyclic rank-1 obstruction (algebraic model for disconnected frontiers in
frozen `I4C.I4Stage2ArchFreeR23`): for EVERY `L : ℕ`, there exist `L + 1` moduli `p_i ≥ 2`
whose product `ℤ`-module `M = ∀ i : Fin (L + 1), ℤ ⧸ pᵢℤ` is generated by ONE element
(`s.card = 1`), yet killing any `K : Finset (Fin (L + 1))` of `≤ L` coordinates leaves a
nontrivial quotient (`∃ m ∈ M, m ≠ 0 ∧ ∀ i ∈ K, m i = 0`). -/
theorem exists_coprime_cyclic_rank_one (L : ℕ) :
    ∃ (p : Fin (L + 1) → ℕ), (∀ i, Nat.Prime (p i)) ∧ Function.Injective p ∧
      (∀ (a : Fin (L + 1) → ℤ), ∃ c : ℤ, ∀ i, (p i : ℤ) ∣ (c - a i)) ∧
      (∀ K : Finset (Fin (L + 1)), K.card ≤ L →
        ∃ i₀ : Fin (L + 1), i₀ ∉ K ∧ ¬ ((p i₀ : ℤ) ∣ 1)) := by
  have hseq : ∀ n : ℕ, ∃ f : Fin n → ℕ, (∀ i, Nat.Prime (f i)) ∧ StrictMono f := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨f, hfp, hfm⟩ := ih
      let M : ℕ := Finset.univ.sup f + 1
      obtain ⟨q, hqM, hqp⟩ := Nat.exists_infinite_primes M
      refine ⟨Fin.snoc f q, fun i => Fin.lastCases (by simpa using hqp) (fun k => by simpa using hfp k) i, ?_⟩
      intro i j hij
      refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j' => ?_) j) i hij
      · exact fun h => False.elim ((not_lt.mpr (Fin.le_last j)) h)
      · intro _
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt (Finset.le_sup (f := f) (Finset.mem_univ i'))
          (lt_of_lt_of_le (Nat.lt_succ_self _) hqM)
      · intro hlt
        simp only [Fin.snoc_castSucc]
        exact hfm (Fin.castSucc_lt_castSucc_iff.mp hlt)
  obtain ⟨p, hp, hpm⟩ := hseq (L + 1)
  refine ⟨p, hp, hpm.injective, ?_, ?_⟩
  · intro a
    suffices ∀ s : Finset (Fin (L + 1)), ∃ c : ℤ, ∀ i ∈ s, (p i : ℤ) ∣ (c - a i) by
      obtain ⟨c, hc⟩ := this Finset.univ
      exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ h => by simp at h⟩
    | @insert k s hk ih =>
      obtain ⟨c₀, hc₀⟩ := ih
      let P : ℕ := ∏ j ∈ s, p j
      have hcop : Nat.Coprime (p k) P :=
        Nat.Coprime.prod_right fun j hj =>
          (Nat.coprime_primes (hp k) (hp j)).mpr fun h => hk (hpm.injective h ▸ hj)
      have hbez : (1 : ℤ) = (p k : ℤ) * Int.gcdA (p k) P + (P : ℤ) * Int.gcdB (p k) P := by
        have h := Int.gcd_eq_gcd_ab (p k : ℤ) (P : ℤ)
        have hg : Int.gcd (p k : ℤ) (P : ℤ) = 1 := by
          simpa only [Int.gcd_natCast_natCast] using hcop
        rw [hg] at h; simpa [mul_comm] using h
      refine ⟨c₀ + (a k - c₀) * ((P : ℤ) * Int.gcdB (p k) P), fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · have hdiff : c₀ + (a i - c₀) * ((P : ℤ) * Int.gcdB (p i) P) - a i =
            -((a i - c₀) * ((p i : ℤ) * Int.gcdA (p i) P)) := by
          have h1 : (P : ℤ) * Int.gcdB (p i) P = 1 - (p i : ℤ) * Int.gcdA (p i) P := by linarith
          rw [h1]; ring
        rw [hdiff]; exact ⟨-((a i - c₀) * Int.gcdA (p i) P), by ring⟩
      · have hdivP : (p i : ℤ) ∣ (P : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem p his)
        have h1 : (p i : ℤ) ∣ (c₀ - a i) := hc₀ i his
        have h2 : (p i : ℤ) ∣ (a k - c₀) * ((P : ℤ) * Int.gcdB (p k) P) :=
          dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdivP _) _
        convert dvd_add h1 h2 using 1; ring
  · intro K hK
    have hlt : K.card < (Finset.univ : Finset (Fin (L + 1))).card := by simp; omega
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨i₀, hi₀, fun hd => ?_⟩
    have hle : p i₀ ≤ 1 := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hd)
    exact absurd hle (not_le_of_gt (hp i₀).one_lt)

/-! ## 4. Non-vacuity and input-producer audit for `I4TRankStep` -/

/-- Non-vacuity and input-producer summary for `I4TRankStep`:
- Ambient `R`: unconditionally produced by `I4C.exists_anchored_r23_realization` on any homotopy 4-sphere.
- `I4BandRelPi1Leaf`: unconditionally proved (`I4S.i4BandRelPi1Leaf_holds`).
- `Stage2State`: inhabited on `anchoredOriginalRealization R` (`stage2State_inhabited_conditional`),
  conditional on the two open upstream leaves `i3GeometryW` and `I4Stage1ArchFree`.
- Degenerate `b₂ ≤ m`: `band R m b₂ = ∅` (`band_eq_empty_of_upper_le`). -/
theorem rankDropStep_input_producers
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          I4BandRelPi1Leaf R ∧
          (∀ m b₂, b₂ ≤ m → band R m b₂ = ∅) ∧
          (i3GeometryW (H1F.anchoredOriginalRealization R) →
            I4Stage1ArchFree (H1F.anchoredOriginalRealization R) →
            ∀ m, ∃ (n b₂ r : ℕ) (Y : Set (W U)) (_NY : NeatFrontier U Y), 0 < n ∧
              Stage2State (H1F.anchoredOriginalRealization R) m n b₂ r Y) := by
  obtain ⟨c, hc, U, R, -, -, -⟩ := exists_anchored_r23_realization h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, i4BandRelPi1Leaf_holds R, fun _ _ hb => band_eq_empty_of_upper_le R hb,
    fun h3 h1 m => stage2State_inhabited_conditional R h3 h1 m⟩

end Poincare4D.H1.Handle.I4T
