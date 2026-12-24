import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_A5_SingleSlideBlockIter5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_A5_ZonesAndPasting5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_StridedMatrixScheduler5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # W2-A5 Part 2B-2: Locally finite separated rounds and multi-color strided block driver

Proves over the abstract single-slide interface `Step2SingleAnnularHandleSlideUpperHalf5D_A5`:
1. `exists_step2_separated_round_A5`: one locally finite separated round of finite block
   handle-slide lists with exact matrix action, preserved inactive attaching spheres,
   preserved `botEmb` and high collar (`1/2 ≤ s.1`), and uniform real radius control.
2. `exists_step2_strided_block_ops_A5`: full finite-stride multi-color scheduling realizing
   an arbitrary family `ops : ∀ k : ℕ, List (ElemUnitStep (rank k))` across ALL blocks
   (including empty blocks `rank k = 0`), with fixed stride `N` depending only on the
   initial radius window and shell-path constant `C`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Function Metric Topology Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold ContDiff BigOperators

section SeparatedRoundA5

variable {W_hi M M₁ ι κ β : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {orient : SmoothOrientation4D M} {belt : ι → AnnularCInfFramedSphere M ∅}

local notation "State" => Step2UpperBlockState W_hi M₁ κ orient belt

set_option maxHeartbeats 2400000 in
/-- One locally finite separated round of finite block handle-slide lists, parameterized
by the abstract single-slide interface `Step2SingleAnnularHandleSlideUpperHalf5D_A5`. -/
theorem exists_step2_separated_round_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5)
    (A : State)
    (rad : W_hi → ℝ) (hrad : Continuous rad) (center : κ → ℝ)
    (K₀ C L D : ℝ) (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hH3 : ∀ j (q : ModelH3), |rad ((A.H.hi.h3Chart j).symm q).1 - center j| ≤ K₀)
    (hCol : ∀ (m : M₁) (s : unitInterval),
      |rad (A.H.hi.collarHiHomeo.symm (m, s)).1 - rad (A.H.hi.collarHiHomeo.symm (m, 0)).1| ≤ K₀)
    (hMidCont : Continuous (rad ∘ A.H.hi.botEmb))
    (hCompact : ∀ a b : ℝ, IsCompact ((rad ∘ A.H.hi.botEmb) ⁻¹' Icc a b))
    (hPaths : HasControlledPaths (rad ∘ A.H.hi.botEmb) C)
    (hBeltLF : LocallyFinite (fun i => Set.range (belt i).core))
    (n : β → ℕ) (e : ∀ b, Fin (n b) ↪ κ)
    (hn : ∀ b, 0 < n b) (hS : Pairwise (Disjoint on fun b => Set.range (e b)))
    (ops : ∀ b, List (ElemUnitStep (n b)))
    (bc : β → ℝ)
    (hGrade : ∀ b j, |center (e b j) - bc b| ≤ D)
    (hActive : ∀ b j x, x ∈ Set.range (A.att (e b j)).core →
      |rad (A.H.hi.botEmb x) - bc b| ≤ L)
    (hSep : ∀ b b', b ≠ b' → 2 * (L + C + 2) < |bc b - bc b'|)
    (hTend : Tendsto bc cofinite atTop) :
    ∃ B : State,
      B.H.hi.botEmb = A.H.hi.botEmb ∧
      (∀ m (s : unitInterval), 1 / 2 ≤ s.1 →
        (B.H.hi.collarHiHomeo.symm (m, s)).1 = (A.H.hi.collarHiHomeo.symm (m, s)).1) ∧
      (∀ j, (∀ b, j ∉ Set.range (e b)) → B.att j = A.att j) ∧
      (∀ i j, (∀ b, j ∉ Set.range (e b)) → B.alg i j = A.alg i j) ∧
      (∀ b i j, B.alg i (e b j) =
        ∑ k : Fin (n b), A.alg i (e b k) * ((ops b).map ElemUnitStep.toMatrix).prod k j) ∧
      ∃ K' : ℝ, 0 ≤ K' ∧
        (∀ j (q : ModelH3), |rad ((B.H.hi.h3Chart j).symm q).1 - center j| ≤ K') ∧
        (∀ m (s : unitInterval),
          |rad (B.H.hi.collarHiHomeo.symm (m, s)).1 - rad (B.H.hi.collarHiHomeo.symm (m, 0)).1| ≤ K') := by
  classical
  let S : β → Finset κ := fun b => Finset.univ.map (e b)
  have hSeq (b : β) : (S b : Set κ) = Set.range (e b) := by
    ext j; simp [S]
  have hSn (b : β) : (S b).Nonempty := ⟨e b ⟨0, hn b⟩, by simp [S]⟩
  have hSd : Pairwise (Disjoint on fun b => (S b : Set κ)) := by
    intro b b' hne
    simpa only [hSeq] using hS hne
  let core := fun j => Set.range (A.att j).core
  have hcore_cpt : ∀ j, IsCompact (core j) := by
    intro j
    letI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    exact isCompact_range (A.att j).core.continuous
  have hcore_path : ∀ j, IsPathConnected (core j) := by
    intro j
    haveI : PathConnectedSpace SphereS2 := isPathConnected_iff_pathConnectedSpace.mp (by
      change IsPathConnected (Metric.sphere (0 : Euc 3) 1)
      apply isPathConnected_sphere _ _ zero_le_one
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      norm_num)
    exact isPathConnected_range (A.att j).core.continuous
  have hcore_disj : Pairwise (Disjoint on core) :=
    fun _ _ hne => (A.H.disjoint_hiTube hne).mono (A.core_subset_tube _) (A.core_subset_tube _)
  have hcore_lf : LocallyFinite core := A.H.locallyFinite_hiTube.subset A.core_subset_tube
  have hActive' : ∀ b j, j ∈ S b → ∀ x ∈ core j,
      |(rad ∘ A.H.hi.botEmb) x - bc b| ≤ L := by
    intro b j hj x hx
    have hj' : j ∈ Set.range (e b) := by rwa [← hSeq b]
    obtain ⟨k, rfl⟩ := hj'
    exact hActive b k x hx
  obtain ⟨U, K, hUo, hUp, hKc, hUK, hKlf, hKd, hSU, hInactive, hWin⟩ :=
    exists_step2_separated_block_zones_A5 (rad ∘ A.H.hi.botEmb) hMidCont hCompact C L hC hL hPaths
      core hcore_cpt (fun j => (A.att j).isSmooth2DTrace_core) hcore_path hcore_disj hcore_lf
      S hSn bc hActive' hSep hTend
  have hCoreEq : ∀ j (θ : SphereS2), (A.att j).core θ =
      A.H.hiTube j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) :=
    step2_annularColumn_core_eq_A5 orient belt A.H A.alg A.columnData
  obtain ⟨ρ, hρ0, hρ1, hFit, hAvoid⟩ :=
    exists_simultaneous_block_tube_clearance A.H.hiTube A.H.continuous_hiTube
      (fun b => (S b : Set κ)) U K hUo (fun b => (hKc b).isClosed) hUK hKlf
      (fun b j hj θ => hCoreEq j θ ▸ hSU b j hj (mem_range_self θ))
      (fun b j hj θ ht => Set.disjoint_left.mp (hInactive b j hj) ht ⟨θ, hCoreEq j θ⟩)
  obtain ⟨A', hbot, _, _, hAtt, hAlg, _, hHigh, hTube, hH3', hCol', _⟩ :=
    exists_step2UpperBlockState_shrink A rad hrad center K₀ hK₀ hH3 hCol ρ hρ0 hρ1
  have hFit' : ∀ b j, j ∈ S b → Set.range (A'.H.hiTube j) ⊆ U b := by
    intro b j hj; rw [hTube j]; exact hFit b j hj
  have hAvoid' : ∀ b j, j ∉ S b → Disjoint (K b) (Set.range (A'.H.hiTube j)) := by
    intro b j hj; rw [hTube j]; exact hAvoid b j hj
  have hfinite (b : β) :
      ∃ B : State, Step2UpperBlockLocal (S b) (U b) (1 / 2) A' B ∧
      ∀ i j, B.alg i (e b j) =
        ∑ k : Fin (n b), A'.alg i (e b k) * ((ops b).map ElemUnitStep.toMatrix).prod k j := by
    obtain ⟨F, hF⟩ := exists_step2_finite_belt_cover hBeltLF (K b) (U b) (hKc b) (hUK b)
    obtain ⟨B, hlocal, hAlgB⟩ := exists_step2UpperBlock_list_A5 hSlide A' (e b) (ops b)
      (hUo b) (hUp b) (hFit' b)
      (fun j hj => (hAvoid' b j hj).mono_left (hUK b)) F hF
      (s₀ := 1 / 2) le_rfl (by norm_num)
    refine ⟨B, hlocal, ?_⟩
    intro i j
    have hEntry := congrArg (fun M : Matrix ι (Fin (n b)) ℤ => M i j) hAlgB
    simpa only [Matrix.of_apply, Matrix.mul_apply] using hEntry
  choose Bs hLoc hAlgBs using hfinite
  have hMid' : ∀ b x, x ∈ K b → |rad (A'.H.hi.botEmb x) - bc b| ≤ L + C + 2 := by
    intro b x hx; rw [hbot]; exact hWin b x hx
  have hGrade' : ∀ b j, j ∈ S b → |center j - bc b| ≤ D := by
    intro b j hj
    have hj' : j ∈ Set.range (e b) := by rwa [← hSeq b]
    rcases hj' with ⟨k, rfl⟩
    exact hGrade b k
  let K₁ := 9 * K₀ + 4
  obtain ⟨B, hBotB, _, hHighB, _hAttIn, hAttOut, hAlgIn, hAlgOut, hH3B, hColB⟩ :=
    exists_step2Controlled_statePaste_A5 A' S hSd U K hUo hKc hUK hKlf hKd hFit' hAvoid'
      Bs hLoc rad center bc K₁ (L + C + 2) D (by dsimp [K₁]; linarith) (by linarith) hD
      hH3' hCol' hMid' hGrade'
  refine ⟨B, hBotB.trans hbot, fun m s hs => (hHighB m s hs).trans (hHigh m s hs), ?_, ?_, ?_,
    K₁ + 4 * (L + C + 2 + D + 2 * K₁), by dsimp [K₁]; linarith, hH3B, hColB⟩
  · intro j hj
    have hn' : ∀ b, j ∉ S b := fun b => by simpa only [← hSeq b, Finset.mem_coe] using hj b
    exact (hAttOut j hn').trans (congrFun hAtt j)
  · intro i j hj
    have hn' : ∀ b, j ∉ S b := fun b => by simpa only [← hSeq b, Finset.mem_coe] using hj b
    exact (hAlgOut i j hn').trans (congrFun (congrFun hAlg i) j)
  · intro b i j
    rw [hAlgIn b i (e b j) (by simp [S]), hAlgBs b i j, hAlg]

end SeparatedRoundA5

section StridedScheduleA5

variable {W_hi M M₁ ι κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {orient : SmoothOrientation4D M} {belt : ι → AnnularCInfFramedSphere M ∅}

local notation "State" => Step2UpperBlockState W_hi M₁ κ orient belt

set_option maxHeartbeats 2400000 in
/-- **Full multi-color strided block realization (`exists_step2_strided_block_ops_A5`)**:
Given ANY family of finite elementary-unit-step lists `ops k : List (ElemUnitStep (rank k))`
indexed by blocks `k : ℕ` whose handle centers lie within `D_rad` of `D_step * k`, chooses
a single finite stride `N` depending only on `K₀, D_rad, C`, runs `N` locally finite
separated rounds via `exists_step2_strided_schedule`, and realizes the exact blockwise
right matrix action on all columns while preserving `botEmb`, high collar (`1/2 ≤ s.1`),
and uniform real radius control. Handles empty blocks (`rank k = 0`) automatically. -/
theorem exists_step2_strided_block_ops_A5
    (hSlide : Step2SingleAnnularHandleSlideUpperHalf5D_A5)
    (A : State)
    (rad : W_hi → ℝ) (hrad : Continuous rad) (center : κ → ℝ)
    (K₀ C : ℝ) (hK₀ : 0 ≤ K₀) (hC : 0 ≤ C)
    (hH3 : ∀ j (q : ModelH3), |rad ((A.H.hi.h3Chart j).symm q).1 - center j| ≤ K₀)
    (hCol : ∀ (m : M₁) (s : unitInterval),
      |rad (A.H.hi.collarHiHomeo.symm (m, s)).1 - rad (A.H.hi.collarHiHomeo.symm (m, 0)).1| ≤ K₀)
    (hMidCont : Continuous (rad ∘ A.H.hi.botEmb))
    (hCompact : ∀ a b : ℝ, IsCompact ((rad ∘ A.H.hi.botEmb) ⁻¹' Icc a b))
    (hPaths : HasControlledPaths (rad ∘ A.H.hi.botEmb) C)
    (hBeltLF : LocallyFinite (fun i => Set.range (belt i).core))
    (rank : ℕ → ℕ) (e : (Σ k : ℕ, Fin (rank k)) ≃ κ)
    (ops : ∀ k : ℕ, List (ElemUnitStep (rank k)))
    (D_step : ℕ) (hD_step : 0 < D_step)
    (D_rad : ℝ) (hD_rad : 0 ≤ D_rad)
    (hGrade : ∀ k (r : Fin (rank k)),
      |center (e ⟨k, r⟩) - (D_step : ℝ) * (k : ℝ)| ≤ D_rad) :
    ∃ B : State,
      B.H.hi.botEmb = A.H.hi.botEmb ∧
      (∀ m (s : unitInterval), 1 / 2 ≤ s.1 →
        (B.H.hi.collarHiHomeo.symm (m, s)).1 = (A.H.hi.collarHiHomeo.symm (m, s)).1) ∧
      (∀ i (k : ℕ) (r : Fin (rank k)),
        B.alg i (e ⟨k, r⟩) =
          ∑ q : Fin (rank k), A.alg i (e ⟨k, q⟩) * ((ops k).map ElemUnitStep.toMatrix).prod q r) ∧
      ∃ K_final : ℝ, 0 ≤ K_final ∧
        (∀ j (q : ModelH3), |rad ((B.H.hi.h3Chart j).symm q).1 - center j| ≤ K_final) ∧
        (∀ m (s : unitInterval),
          |rad (B.H.hi.collarHiHomeo.symm (m, s)).1 -
            rad (B.H.hi.collarHiHomeo.symm (m, 0)).1| ≤ K_final) := by
  classical
  let L : ℝ := K₀ + D_rad
  have hL : 0 ≤ L := by dsimp [L]; linarith
  let W : ℝ := L + C + 2
  let N : ℕ := ⌈2 * W⌉₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hW_lt : 2 * W < (N : ℝ) := by
    have hceil : 2 * W ≤ (⌈2 * W⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [N]; push_cast; linarith
  let Q : ∀ k : ℕ, Matrix (Fin (rank k)) (Fin (rank k)) ℤ :=
    fun k => ((ops k).map ElemUnitStep.toMatrix).prod
  have hActiveInit : ∀ k (r : Fin (rank k)) (x : M),
      x ∈ Set.range (A.att (e ⟨k, r⟩)).core →
      |rad (A.H.hi.botEmb x) - (D_step : ℝ) * (k : ℝ)| ≤ L := by
    intro k r x hx
    have hc := step2_annularColumn_core_radius_A5 orient belt A.H A.alg A.columnData
      rad center K₀ hH3 (e ⟨k, r⟩) x hx
    have hg := hGrade k r
    rw [abs_le] at hc hg ⊢
    dsimp only [L]
    constructor <;> linarith [hc.1, hc.2, hg.1, hg.2]
  let Good : ℕ → State → Prop := fun _ S =>
    S.H.hi.botEmb = A.H.hi.botEmb ∧
    (∀ m (s : unitInterval), 1 / 2 ≤ s.1 →
      (S.H.hi.collarHiHomeo.symm (m, s)).1 = (A.H.hi.collarHiHomeo.symm (m, s)).1) ∧
    ∃ K_s : ℝ, 0 ≤ K_s ∧
      (∀ j (q : ModelH3), |rad ((S.H.hi.h3Chart j).symm q).1 - center j| ≤ K_s) ∧
      (∀ m (s : unitInterval),
        |rad (S.H.hi.collarHiHomeo.symm (m, s)).1 -
          rad (S.H.hi.collarHiHomeo.symm (m, 0)).1| ≤ K_s)
  have hGood0 : Good 0 A := ⟨rfl, fun _ _ _ => rfl, K₀, hK₀, hH3, hCol⟩
  obtain ⟨B, hGoodB, hFinal⟩ := exists_step2_strided_schedule e
    (fun S : State => S.att) (fun S : State => S.alg) Q N hN A Good hGood0 (by
      intro c hc S hGoodS hInv
      rcases hGoodS with ⟨hBotS, hHighS, K_s, hKs, hH3S, hColS⟩
      let β := {k : ℕ // k % N = c ∧ 0 < rank k}
      let n : β → ℕ := fun b => rank b.1
      let eb : ∀ b : β, Fin (n b) ↪ κ := fun b =>
        ⟨fun r => e ⟨b.1, r⟩, fun r₁ r₂ h => by
          have hsig := e.injective h
          exact eq_of_heq (Sigma.mk.inj hsig).2⟩
      have hnb : ∀ b : β, 0 < n b := fun b => b.2.2
      have hDisj : Pairwise (Disjoint on fun b : β => Set.range (eb b)) := by
        intro b₁ b₂ hne
        change Disjoint (Set.range (eb b₁)) (Set.range (eb b₂))
        rw [Set.disjoint_left]
        rintro _ ⟨r₁, rfl⟩ ⟨r₂, hEq⟩
        have hsig := e.injective hEq
        exact hne (Subtype.ext (Sigma.mk.inj hsig).1.symm)
      let ops_b : ∀ b : β, List (ElemUnitStep (n b)) := fun b => ops b.1
      let bc : β → ℝ := fun b => (D_step : ℝ) * (b.1 : ℝ)
      have hGrade_b : ∀ b (r : Fin (n b)), |center (eb b r) - bc b| ≤ D_rad :=
        fun b r => hGrade b.1 r
      have hActive_b : ∀ b (r : Fin (n b)) (x : M),
          x ∈ Set.range (S.att (eb b r)).core →
          |rad (S.H.hi.botEmb x) - bc b| ≤ L := by
        intro b r x hx
        have hatt_eq : S.att (e ⟨b.1, r⟩) = A.att (e ⟨b.1, r⟩) :=
          hInv.1 b.1 r (le_of_eq b.2.1.symm)
        rw [hBotS]
        exact hActiveInit b.1 r x (hatt_eq ▸ hx)
      have hSep_b : ∀ b b' : β, b ≠ b' → 2 * (L + C + 2) < |bc b - bc b'| := by
        intro b b' hne
        exact step2_stride_separates_A5 D_step N hD_step hN W hW_lt
          (fun h => hne (Subtype.ext h)) (b.2.1.trans b'.2.1.symm)
      have hTend_b : Tendsto bc cofinite atTop := by
        rw [Filter.tendsto_atTop]
        intro R
        have hfin : {b : β | bc b < R}.Finite := by
          let M : ℕ := ⌈max R 0⌉₊ + 1
          have hsub : {b : β | bc b < R} ⊆ Subtype.val ⁻¹' (Finset.range M : Set ℕ) := by
            intro b hb
            simp only [mem_setOf_eq, bc] at hb
            simp only [mem_preimage, Finset.mem_coe, Finset.mem_range]
            have hD1 : (1 : ℝ) ≤ (D_step : ℝ) := by exact_mod_cast hD_step
            have hbR : (b.1 : ℝ) < R := by nlinarith [Nat.cast_nonneg (α := ℝ) b.1]
            have hlt : (b.1 : ℝ) < (M : ℝ) := by
              have h1 : max R 0 ≤ (⌈max R 0⌉₊ : ℝ) := Nat.le_ceil _
              have h2 : R ≤ max R 0 := le_max_left _ _
              dsimp only [M]; push_cast; linarith
            exact_mod_cast hlt
          exact ((Finset.range M).finite_toSet.preimage Subtype.val_injective.injOn).subset hsub
        rw [Filter.eventually_cofinite]
        exact hfin.subset (fun b hb => lt_of_not_ge hb)
      have hMidContS : Continuous (rad ∘ S.H.hi.botEmb) := by rw [hBotS]; exact hMidCont
      have hCompactS : ∀ a b : ℝ, IsCompact ((rad ∘ S.H.hi.botEmb) ⁻¹' Icc a b) := by
        rw [hBotS]; exact hCompact
      have hPathsS : HasControlledPaths (rad ∘ S.H.hi.botEmb) C := by
        rw [hBotS]; exact hPaths
      obtain ⟨B, hBotB, hHighB, hAttOut, hAlgOut, hAlgIn, K', hK', hH3B, hColB⟩ :=
        exists_step2_separated_round_A5 hSlide S rad hrad center K_s C L D_rad
          hKs hC hL hD_rad hH3S hColS hMidContS hCompactS hPathsS hBeltLF
          n eb hnb hDisj ops_b bc hGrade_b hActive_b hSep_b hTend_b
      refine ⟨B, ⟨hBotB.trans hBotS,
        fun m s hs => (hHighB m s hs).trans (hHighS m s hs),
        K', hK', hH3B, hColB⟩, ?_, ?_, ?_⟩
      · intro k r hne
        apply hAttOut (e ⟨k, r⟩)
        intro b hmem
        rcases hmem with ⟨r', hEq⟩
        have hk : b.1 = k := (Sigma.mk.inj (e.injective hEq)).1
        exact hne (hk ▸ b.2.1)
      · intro k r i hne
        apply hAlgOut i (e ⟨k, r⟩)
        intro b hmem
        rcases hmem with ⟨r', hEq⟩
        have hk : b.1 = k := (Sigma.mk.inj (e.injective hEq)).1
        exact hne (hk ▸ b.2.1)
      · intro k r i hk
        let b : β := ⟨k, hk, lt_of_le_of_lt (Nat.zero_le r.1) r.isLt⟩
        exact hAlgIn b i r)
  rcases hGoodB with ⟨hBotB, hHighB, K_final, hK_final, hH3B, hColB⟩
  exact ⟨B, hBotB, hHighB, hFinal, K_final, hK_final, hH3B, hColB⟩

end StridedScheduleA5

#print axioms exists_step2_separated_round_A5
#print axioms exists_step2_strided_block_ops_A5

end Poincare4DModern.Outer
