import I4THalfHandleH2
import I4TRankStep
import I4SSourceBandStage2

/-!
# Two-Step Stage 2 Reduction (Frozen Target + R24 Connected-Frontier Proposal) (`I4TTwoStepStage2`)
1. Frozen `I4C.I4Stage2ArchFreeR23 R`: `I4Stage2TwoStepRankDrop R` (2 steps, `L₂ = 2 * r`, weaker than
   `I4Stage2RankDropStep R`, bypasses `any_batch_kill_mem_nullFrontier`) + conditional T3 assembly.
2. Proposed R24 connected-frontier split (rule 3.5): `connected_frontier_of_interior_subtract`,
   `I4Stage1ConnectedR24` / `I4Stage2ConnectedR24`, assembly `i4GeometryWR22_of_stage1_stage2_R24`,
   non-vacuity `exists_anchored_r24_realization`, and Step-1-only leaf `I4Stage2ConnectedHalfPrepLeaf`
   with Step 2 fully compiled (`i4Stage2ConnectedR24_of_half_prep_leaf`).
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical
namespace Poincare4D.H1.Handle.I4T
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I5X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## 1. Two-step route-B2 residue for the exact frozen `I4C.I4Stage2ArchFreeR23 R` -/

/-- One zero-handle padding step (`j = 0`, `O = ∅`) leaves the tail unchanged. -/
theorem stepW_pad_one {B X : Set (W U)} {N : NeatFrontier U X}
    {P : Set (W U) → Prop} (hP : P X) :
    stepW i4AllowedR22 B X N (fun Y _ => P Y) := by
  refine ⟨.subtract, 0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    ∅, isOpen_empty, fun i => Fin.elim0 i, empty_subset B, fun Res => ?_⟩
  have hEq : Res.tail = X := by simpa only [sdiff_empty] using Res.outside
  dsimp only; rwa [hEq]

/-- Two-step rank-drop residue (route B2): two allowed steps in the fixed band lower the rank
bound by one and return `Stage2State`. Unlike `I4Stage2RankDropStep`, Step 1 may be a
`.half (minusSide n)` 1-handle enlarging `NullFrontierSubmodule` before Step 2 kills the class. -/
def I4Stage2TwoStepRankDrop (R : OriginalRealization U) : Prop :=
  ∀ (m n b₂ k : ℕ), 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X),
    Stage2State R m n b₂ (k + 1) X →
    ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)) →
    iterProg (stepW i4AllowedR22) 2 (band R m b₂) X N (fun Y _ => Stage2State R m n b₂ k Y)

/-- `I4Stage2TwoStepRankDrop` is weaker than Session 1's `I4Stage2RankDropStep`. -/
theorem two_step_rank_drop_of_rank_drop_step (R : OriginalRealization U)
    (hStep : I4Stage2RankDropStep R) : I4Stage2TwoStepRankDrop R := by
  intro m n b₂ k hn X N hS hSub
  exact stepW_mono (hStep m n b₂ k hn X N hS hSub) fun Y _ hY => stepW_pad_one hY

/-- Two-step rank drop implies the EXACT frozen `I4C.I4Stage2ArchFreeR23 R`, with `L₂ = 2 * r`. -/
theorem i4Stage2ArchFreeR23_of_two_step_rank_drop (R : OriginalRealization U)
    (hStep : I4Stage2TwoStepRankDrop R) : I4Stage2ArchFreeR23 R := by
  intro m n b₁ b₂ r hn hbb
  have hRun : ∀ (k : ℕ) (X : Set (W U)) (N : NeatFrontier U X), Stage2State R m n b₂ k X →
      iterProg (stepW i4AllowedR22) (2 * k) (band R m b₂) X N (fun Y _ => InvUpTo 4 n Y) := by
    intro k
    induction k with
    | zero =>
      intro X N hS
      exact stage2_zero_rank N hS.2.2.1 hS.2.2.2.2.2.2 0
    | succ k ih =>
      intro X N hS
      by_cases hSub : Subsingleton (integralRelativeHomology 2 (minusBoundary n X))
      · exact stage2_zero_rank N hS.2.2.1 ((h2GenBound_zero_iff n X).mpr hSub) (2 * (k + 1))
      · have hlen : 2 + 2 * k = 2 * (k + 1) := by omega
        rw [← hlen]
        exact iterProg_stepW_bind (hStep m n b₂ k hn X N hS hSub) fun Y NY hY => ih Y NY hY
  refine ⟨2 * r, fun Y NY hY hAbove hfr hdeep hInv hMeet hFront hAF hGen hPi => ?_⟩
  exact hRun r Y NY ⟨hY, hAbove, hInv, hMeet, hFront,
    stage2BandState_of_r23_input R hbb hfr hdeep hAF hPi, hGen⟩

/-- Conditional T3 assembly from `I4Stage2TwoStepRankDrop`. -/
theorem i4GeometryWR22_of_stage1_and_two_step_rank_drop (R : OriginalRealization U)
    (hStep : I4Stage2TwoStepRankDrop R) : I4Stage1ArchFree R → i4GeometryWR22 R := fun h1 =>
  i4GeometryWR22_of_stage1_stage2_R23 R h1 (i4BandRelPi1Leaf_holds R)
    (i4Stage2ArchFreeR23_of_two_step_rank_drop R hStep)

/-! ## 2. Proposed R24 connected-frontier split (rule 3.5) and full Step 2 compilation -/

/-- Any subtraction supported inside `interiorStratum U` preserves connected frontier when
`I4ArchFree` held before and `FrontierComponentsMeetSide` holds after. -/
theorem connected_frontier_of_interior_subtract {s : Side} {X : Set (W U)}
    {N : NeatFrontier U X} {j : ℕ} {S : Fin j → HandleSiteR2 X N .subtract} {O : Set (W U)}
    (hO : closure O ⊆ interiorStratum U) (Res : HandleResultR2 X N .subtract S O)
    (hConn : Subsingleton (ConnectedComponents (frontier X)))
    (hAF : I4ArchFree s X) (hFrontY : FrontierComponentsMeetSide U s Res.tail) :
    Subsingleton (ConnectedComponents (frontier Res.tail)) := by
  have hCorner : frontierSide s Res.tail = frontierSide s X := by
    ext w; constructor
    · rintro ⟨hy, hs⟩
      exact ⟨(frontier_eq_off_support Res fun h =>
        (sideSet_disjoint_interiorStratum s).le_bot ⟨hs, hO h⟩).mp hy, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨(frontier_eq_off_support Res fun h =>
        (sideSet_disjoint_interiorStratum s).le_bot ⟨hs, hO h⟩).mpr hx, hs⟩
  let eC : frontierSide s Res.tail ≃ₜ frontierSide s X := Homeomorph.setCongr hCorner
  have hSubSideY : Subsingleton (ConnectedComponents (frontierSide s Res.tail)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨u, rfl⟩ := cc_exists_mk a
    obtain ⟨v, rfl⟩ := cc_exists_mk b
    have hEqX : ConnectedComponents.mk (eC u) = ConnectedComponents.mk (eC v) :=
      hAF (hConn.allEq _ _)
    have hh := congrArg (ccMap ⟨eC.symm, eC.symm.continuous⟩) hEqX
    rw [ccMap_mk, ccMap_mk] at hh
    change ConnectedComponents.mk (eC.symm (eC u)) = ConnectedComponents.mk (eC.symm (eC v)) at hh
    rwa [eC.symm_apply_apply, eC.symm_apply_apply] at hh
  have liftSide (z : frontier Res.tail) :
      ∃ w : frontierSide s Res.tail,
        ConnectedComponents.mk z = ccMap (inclFrontierSide s Res.tail) (ConnectedComponents.mk w) := by
    obtain ⟨w, hw_cc, _, hws⟩ := hFrontY z.val z.property
    have hwf : w ∈ frontier Res.tail := connectedComponentIn_subset (frontier Res.tail) z.val hw_cc
    refine ⟨⟨w, hwf, hws⟩, ?_⟩
    rw [ccMap_mk]; apply ConnectedComponents.coe_eq_coe.mpr
    rw [connectedComponentIn_eq_image z.property] at hw_cc
    obtain ⟨z', hz', hzw⟩ := hw_cc
    have : z' = inclFrontierSide s Res.tail ⟨w, hwf, hws⟩ := Subtype.ext hzw
    rw [← this]; exact connectedComponent_eq hz'
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := cc_exists_mk a
  obtain ⟨y, rfl⟩ := cc_exists_mk b
  obtain ⟨wx, hwx⟩ := liftSide x
  obtain ⟨wy, hwy⟩ := liftSide y
  rw [hwx, hwy, hSubSideY.allEq (ConnectedComponents.mk wx) (ConnectedComponents.mk wy)]

/-- Proposed R24 Stage 1 target: `I4Stage1ArchFree` plus connected frontier. -/
def I4Stage1ConnectedR24 (R : OriginalRealization U) : Prop :=
  ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
    X ⊆ {x | R.inputs.level m < R.function x} → ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ b₁ r L₁ : ℕ, h ≤ b₁ ∧ iterProg (stepW i4AllowedR22) L₁ (band R m b₁) X N
        (fun Y _ => IsClosed Y ∧ Y ⊆ X ∧ frontier Y ⊆ band R m b₁ ∧
          Y \ band R m b₁ = X \ band R m b₁ ∧ InvUpTo 3 n Y ∧
          ComponentsMeetFrontier U (minusSide n) Y ∧ FrontierComponentsMeetSide U (minusSide n) Y ∧
          I4ArchFree (minusSide n) Y ∧ Subsingleton (ConnectedComponents (frontier Y)) ∧
          H2GenBound n r Y ∧ {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y ∧
          ∀ b₂, b₁ ≤ b₂ → BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) X →
            BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Y)

/-- Proposed R24 Stage 2 target: `I4Stage2ArchFreeR23` with connected frontier. -/
def I4Stage2ConnectedR24 (R : OriginalRealization U) : Prop :=
  ∀ (m n b₁ b₂ r : ℕ), 0 < n → b₁ ≤ b₂ →
    ∃ L₂ : ℕ, ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y →
      Y ⊆ {x | R.inputs.level m < R.function x} → frontier Y ⊆ band R m b₁ →
      {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y → InvUpTo 3 n Y →
      ComponentsMeetFrontier U (minusSide n) Y → FrontierComponentsMeetSide U (minusSide n) Y →
      I4ArchFree (minusSide n) Y → Subsingleton (ConnectedComponents (frontier Y)) →
      H2GenBound n r Y → BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Y →
      iterProg (stepW i4AllowedR22) L₂ (band R m b₂) Y NY (fun Z _ => InvUpTo 4 n Z)

/-- Rule 3.5(b) re-proved assembly for the proposed R24 connected-frontier split
(with proved `i4BandRelPi1Leaf_holds R` already substituted). -/
theorem i4GeometryWR22_of_stage1_stage2_R24 (R : OriginalRealization U)
    (hStage1 : I4Stage1ConnectedR24 R) (hStage2 : I4Stage2ConnectedR24 R) :
    i4GeometryWR22 R := by
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ fun k => (R.inputs.lower k).trans (R.inputs.upper k)
  obtain ⟨d, hd⟩ := i4BandRelPi1Leaf_holds R
  refine ⟨d, fun m n hn X N hX hInv hQ4 habove h hdeep => ?_⟩
  have hab0 : X ⊆ {x | R.inputs.level m < R.function x} := fun x hx =>
    lt_of_le_of_lt (hmono.monotone (Nat.le_add_right m d)) (habove hx)
  obtain ⟨b₁, r, L₁, hb₁, hS1⟩ := hStage1 m n hn X N hX hInv hQ4 hab0 h hdeep
  have hdeep1 : {x | R.inputs.level b₁ ≤ R.function x} ⊆ X := fun x hx =>
    hdeep (le_trans (hmono.monotone hb₁) hx)
  obtain ⟨b₂, hb₂, hBP_X⟩ := hd m n hn X N hX hInv habove b₁ hdeep1
  obtain ⟨L₂, hS2⟩ := hStage2 m n b₁ b₂ r hn hb₂
  have hband_sub : band R m b₁ ⊆ band R m b₂ := fun x hx =>
    ⟨hx.1, lt_of_lt_of_le hx.2 (hmono.monotone hb₂)⟩
  refine ⟨b₂, le_trans hb₁ hb₂, L₁ + L₂,
    iterProg_stepW_bind (iterProg_stepW_mono hband_sub (fun _ _ h => h) hS1) ?_⟩
  intro Y NY ⟨hY, hYX, hfrY, _, hInvY, hQ4Y, hFCMY, hAFY, hConnY, hGenY, hdeepY, hBP_pres⟩
  exact hS2 Y NY hY (hYX.trans hab0) hfrY hdeepY hInvY hQ4Y hFCMY hAFY hConnY hGenY
    (hBP_pres b₂ hb₂ hBP_X)

/-- Rule 3.5(a) non-vacuity of the proposed R24 connected-frontier assembly. -/
theorem exists_anchored_r24_realization
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
            (i3GeometryW R → I4Stage1ConnectedR24 R → I4Stage2ConnectedR24 R →
              i5GeometryW R → H1Target R) := by
  obtain ⟨c, hc, U, R, init, meets, hasm⟩ := exists_anchored_h1Target_of_i3_i4R22_i5 h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, init, meets, fun h3 hS1 hS2 h5 =>
    hasm h3 (i4GeometryWR22_of_stage1_stage2_R24 R hS1 hS2) h5⟩

/-- Connected Stage 2 core state (without rank bound). -/
def ConnectedStage2Core (R : OriginalRealization U) (m n : ℕ) (Y : Set (W U)) : Prop :=
  IsClosed Y ∧ Y ⊆ {x | R.inputs.level m < R.function x} ∧ InvUpTo 3 n Y ∧
    ComponentsMeetFrontier U (minusSide n) Y ∧ FrontierComponentsMeetSide U (minusSide n) Y ∧
    Subsingleton (ConnectedComponents (frontier Y))

/-- Step-1-ONLY geometric leaf for R24 Stage 2: one `.half (minusSide n)` 1-handle batch moves
one class `g` into a source-band frontier-only 2-disk. Step 2 is compiled unconditionally below. -/
def I4Stage2ConnectedHalfPrepLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m n b₂ : ℕ), 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X),
    ConnectedStage2Core R m n X → Stage2BandState R m n b₂ X →
    ∀ g : integralRelativeHomology 2 (minusBoundary n X),
      ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract)
        (hhalf : ∀ i, (S i).placement = .half (minusSide n)),
        (∀ i, (S i).k = 1) ∧ Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
        ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ band R m b₂ ∧
          ∀ Res : HandleResultR2 X N .subtract S O,
            ConnectedStage2Core R m n Res.tail ∧
            ∃ (b₁ : ℕ), b₁ ≤ b₂ ∧ frontier Res.tail ⊆ band R m b₁ ∧
              ∃ (hdeep : originalTail R b₁ ⊆ Res.tail), I4ArchFree (minusSide n) Res.tail ∧
                BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Res.tail ∧
                ∃ (f : C(UnitDisk, Res.tail)), (∀ z, (f z).val ∈ band R m b₁ ∩ interiorStratum U) ∧
                  ∃ (hfF : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f z).val ∈ frontier Res.tail)
                    (c : integralRelativeHomology 2 unitDiskBoundary),
                    integralRelativeHomologyMap 2 f (fun z hz => Or.inl (hfF z hz)) c =
                      halfSubtractH2Equiv n N hhalf Res (isCompact_frontier_of_compactCompl
                        (isCompact_compactCompl_of_deep R (h := b₁) hdeep)) g

/-- Full Step-2 compilation: `I4Stage2ConnectedHalfPrepLeaf R` (Step 1 only!) implies
`I4Stage2ConnectedR24 R` with `L₂ = 2 * r`, bypassing `.mixed` impossibility, the single-step
commutator obstruction, and disconnected-frontier prime-product torsion. -/
theorem i4Stage2ConnectedR24_of_half_prep_leaf (R : OriginalRealization U)
    (hPrep : I4Stage2ConnectedHalfPrepLeaf R) : I4Stage2ConnectedR24 R := by
  classical
  intro m n b₁ b₂ r hn hbb
  have hRun : ∀ (k : ℕ) (X : Set (W U)) (N : NeatFrontier U X),
      ConnectedStage2Core R m n X → Stage2BandState R m n b₂ X → H2GenBound n k X →
      iterProg (stepW i4AllowedR22) (2 * k) (band R m b₂) X N (fun Z _ => InvUpTo 4 n Z) := by
    intro k
    induction k with
    | zero =>
      intro X N hCore _ hGen
      exact stage2_zero_rank N hCore.2.2.1 hGen 0
    | succ k ih =>
      intro X N hCore hBand ⟨s, hs, hspan⟩
      by_cases hSub : Subsingleton (integralRelativeHomology 2 (minusBoundary n X))
      · exact stage2_zero_rank N hCore.2.2.1 ((h2GenBound_zero_iff n X).mpr hSub) (2 * (k + 1))
      have he : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h =>
        hSub ((h2GenBound_zero_iff n X).mp ⟨s, by simp [h], hspan⟩)
      obtain ⟨g, hg⟩ := he
      obtain ⟨j, S, hhalf, hk1, hdisj, O, hO, hSO, hOB, hRes1⟩ := hPrep m n b₂ hn X N hCore hBand g
      have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hlen]
      refine ⟨.subtract, j, S, fun i => ⟨rfl, Or.inl (hk1 i)⟩, hdisj, O, hO, hSO, hOB, fun Res₁ => ?_⟩
      obtain ⟨hCore1, b₁', hbb', hfr1, hdeep1, hAF1, hPi1, f, hfO, hfF, c, hfg⟩ := hRes1 Res₁
      have hK1 := isCompact_compactCompl_of_deep R (h := b₁') hdeep1
      have hfrK1 := isCompact_frontier_of_compactCompl hK1
      let e := halfSubtractH2Equiv n N hhalf Res₁ hfrK1
      let s₁ := s.image e
      have hs₁ : s₁.card ≤ k + 1 := Finset.card_image_le.trans hs
      have hspan₁ : Submodule.span ℤ (s₁ : Set (integralRelativeHomology 2 (minusBoundary n Res₁.tail))) = ⊤ := by
        dsimp only [s₁]
        rw [Finset.coe_image]
        change Submodule.span ℤ (e.toLinearMap '' (s : Set (integralRelativeHomology 2 (minusBoundary n X)))) = ⊤
        rw [← Submodule.map_span, hspan]
        exact eq_top_iff.mpr fun b _ => ⟨e.symm b, Submodule.mem_top, e.apply_symm_apply b⟩
      have hg₁ : e g ∈ s₁ := Finset.mem_image_of_mem e hg
      let O₂ := band R m b₁' ∩ interiorStratum U
      have hO₂ : IsOpen O₂ := (I4C.isOpen_band R m b₁').inter isOpen_interiorStratum
      obtain ⟨S₂, hk₂, hp₂, V, hV, hSV, hVcl, hKill⟩ :=
        single_interior_site_kills_filling_class R n Res₁.neat hCore1.1 hK1 hO₂ inter_subset_right f hfO hfF c
      have hV₁ : closure V ⊆ band R m b₁' := hVcl.trans inter_subset_left
      have hV₂ : closure V ⊆ band R m b₂ := hV₁.trans hPi1.1
      have hVI : closure V ⊆ interiorStratum U := hVcl.trans inter_subset_right
      have hVB₂ : V ⊆ band R m b₂ := subset_closure.trans hV₂
      have hVOI : V ⊆ interiorStratum U := subset_closure.trans hVI
      refine ⟨.subtract, 1, S₂, fun i => ⟨rfl, Or.inr (Subsingleton.elim i 0 ▸ hk₂)⟩,
        fun i i' h => False.elim (h (Subsingleton.elim i i')), V, hV,
        fun i => Subsingleton.elim i 0 ▸ hSV, hVB₂, fun Res₂ => ?_⟩
      obtain ⟨hfr2, hdeep2⟩ := single_subtract_retains_band_data R hV₁ Res₂ hfr1 hdeep1
      have hAF2 := archFree_of_single_interior_two Res₁.neat hp₂ hk₂ hVI Res₂ hAF1
      have hPi2 := bandRelPi1From_after_single_interior Res₁.neat (I4C.isOpen_band R m b₂)
        (hfr1.trans hPi1.1) hPi1 hp₂ hV₂ hVOI Res₂
      have hFront2 := frontierComponentsMeetSide_of_single_interior_subtract Res₁.neat hp₂ Res₂ hCore1.2.2.2.2.1
      have hConn2 := connected_frontier_of_interior_subtract hVI Res₂ hCore1.2.2.2.2.2 hAF1 hFront2
      have hK2 := isCompact_frontier_of_compactCompl (isCompact_compactCompl_of_deep R (h := b₁') hdeep2)
      have hKillG : integralRelativeHomologyMap 2 (ContinuousMap.id Res₁.tail)
          (subset_minusBoundary_traceMinus n Res₂.nested) (e g) = 0 := by
        rw [← hfg]; exact hKill Res₂
      have hGen2 : H2GenBound n k Res₂.tail :=
        h2GenBound_drop_of_single_interior_kill n Res₁.neat hp₂ hk₂ hVI Res₂ hK2 s₁ hs₁ hspan₁ hg₁ hKillG
      exact ih Res₂.tail Res₂.neat
        ⟨Res₂.closed, Res₂.nested.trans hCore1.2.1,
          invUpTo_three_of_single_interior_subtract R hCore1.1 hp₂ hVB₂ Res₂ hCore1.2.2.1,
          single_interior_componentsMeetFrontier hVOI Res₂ hCore1.2.2.2.1, hFront2, hConn2⟩
        ⟨b₁', hbb', hfr2, hdeep2, hAF2, hPi2⟩ hGen2
  refine ⟨2 * r, fun Y NY hY hAbove hfr hdeep hInv hMeet hFront hAF hConn hGen hPi => ?_⟩
  exact hRun r Y NY ⟨hY, hAbove, hInv, hMeet, hFront, hConn⟩
    (stage2BandState_of_r23_input R hbb hfr hdeep hAF hPi) hGen

end Poincare4D.H1.Handle.I4T
