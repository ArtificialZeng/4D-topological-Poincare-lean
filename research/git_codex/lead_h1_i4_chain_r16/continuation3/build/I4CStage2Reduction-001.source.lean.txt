import I4CCompactH1FG
import I4CTraceH1Single
import I4CTunnelStage1
import I4CAnchorH1

/-!
# Canonical reductions of `i4GeometryWR22 R` and anchored H1 (`I4CStage2Reduction`)

Assembles ALL unconditionally proved Continuation 3 theorems:
- `i4CompactH1FG_holds` & `i4FiniteGenH2_holds` (closes master-frame leaf #1 and all of I4a)
- `i4TunnelSeq_holds` (closes T2 / Stage 1 tunneling unconditionally via `seqProg (stepW i4AllowedR22)`)
- `invUpTo_three_of_single_interior_subtract` (single-handle `Inv1–3` preservation, `k = 1, 2`)
- `single_interior_componentsMeetFrontier` & `frontierComponentsMeetSide_of_single_interior_subtract`
- `traceH1_subsingleton_of_single_interior_two` & `h2_quotient_surjective_of_single_interior_two`
- `i4SubtractionExcision_holds` (Run 1)

Proves:
1. `i4GeometryWR22_of_three_master_leaves` and `h1Target_of_i3_i4ThreeLeaves_i5`:
   discharges `I4CompactH1FG` AND Stage 1 tunneling unconditionally from the 5-leaf master contract!
2. `i4Stage2_seq_of_single_kill` and `i4Stage2_seq_of_hurewicz_realize`:
   on any connected-frontier `InvUpTo 3` tail, discharges `I4CompactH1FG`, `I4FiniteGenH2`,
   single-handle `I4TraceH1Zero`, single-handle `Inv1–3`, and `FrontierComponentsMeetSide`
   preservation UNCONDITIONALLY, reducing all of Stage 2 to `I4RelHurewiczSurj U` + `I4RealizeRelDisk R`!
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Monotonicity of `iterProg (stepW allowed)` in the allowed band `B` and postcondition `Q`. -/
theorem iterProg_stepW_mono {allowed : Mode → Placement → ℕ → Prop} {B B' : Set (W U)} (hBB : B ⊆ B')
    {L : ℕ} {X : Set (W U)} {N : NeatFrontier U X} :
    ∀ {Q₁ Q₂ : ∀ Y : Set (W U), NeatFrontier U Y → Prop},
      (∀ Y NY, Q₁ Y NY → Q₂ Y NY) →
      iterProg (stepW allowed) L B X N Q₁ → iterProg (stepW allowed) L B' X N Q₂ := by
  induction L generalizing X N with
  | zero => intro Q₁ Q₂ hQ h; exact hQ X N h
  | succ L ih =>
    intro Q₁ Q₂ hQ ⟨mode, j, S, hall, hdisj, O, hO, hSO, hOB, hRes⟩
    exact ⟨mode, j, S, hall, hdisj, O, hO, hSO, hOB.trans hBB, fun Res => ih hQ (hRes Res)⟩

/-- Sequential composition of `iterProg (stepW allowed)` inside a common band `B`. -/
theorem iterProg_stepW_bind {allowed : Mode → Placement → ℕ → Prop} {B : Set (W U)}
    {L₁ L₂ : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {P₁ Q : ∀ Y : Set (W U), NeatFrontier U Y → Prop}
    (h1 : iterProg (stepW allowed) L₁ B X N P₁)
    (h2 : ∀ Y NY, P₁ Y NY → iterProg (stepW allowed) L₂ B Y NY Q) :
    iterProg (stepW allowed) (L₁ + L₂) B X N Q := by
  induction L₁ generalizing X N with
  | zero => simpa using h2 X N h1
  | succ L₁ ih =>
    rcases h1 with ⟨mode, j, S, hall, hdisj, O, hO, hSO, hOB, hRes⟩
    rw [Nat.succ_add]
    exact ⟨mode, j, S, hall, hdisj, O, hO, hSO, hOB, fun Res => ih (hRes Res)⟩

/-- MASTER-FRAME REDUCTION: discharges `I4CompactH1FG U` AND Stage 1 tunneling (`I4TunnelIsolatedFrontier`)
UNCONDITIONALLY from the 5-leaf master-frame contract, leaving only the 3 Stage 2 leaves! -/
theorem i4GeometryWR22_of_three_master_leaves (R : OriginalRealization U)
    (hTraceH1 : I4TraceH1Zero U) (hBatch : I4GeneratorBatchConnected R)
    (hInv123 : I4PreservesInv123 R) : i4GeometryWR22 R := by
  have hFG : I4FiniteGenH2 R := i4FiniteGenH2_holds R
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun k => (R.inputs.lower k).trans (R.inputs.upper k))
  obtain ⟨d, hd⟩ := hBatch
  refine ⟨d, fun m n hn X N hX hInv hQ4 habove h hdeep => ?_⟩
  have hab0 : X ⊆ {x | R.inputs.level m < R.function x} := fun x hx =>
    lt_of_le_of_lt (hmono.monotone (Nat.le_add_right m d)) (habove hx)
  obtain ⟨b₁, hb₁, L₁, hStage1⟩ := i4TunnelSeq_holds R m n hn X N hX hInv hQ4 hab0 h hdeep
  obtain ⟨b₂, hb₂, hbatch₂⟩ := hd m n b₁ hn
  have hband_sub : band R m b₁ ⊆ band R m b₂ := fun x hx =>
    ⟨hx.1, lt_of_lt_of_le hx.2 (hmono.monotone hb₂)⟩
  refine ⟨b₂, le_trans hb₁ hb₂, L₁ + 1,
    iterProg_stepW_bind (iterProg_stepW_mono hband_sub (fun _ _ h => h) hStage1) ?_⟩
  intro Y NY ⟨hY, hYX, hInv₁, hQ4₁, hF₁, hdeep₁⟩
  have hab₁ : Y ⊆ {x | R.inputs.level (m + d) < R.function x} := fun x hx => habove (hYX hx)
  have hK₁ : IsCompact (compactCompl Y) := isCompact_compactCompl_of_deep R hdeep₁
  obtain ⟨j₂, S₂, hk₂, hdisj₂, O₂, hO₂, hSO₂, hOB₂, hzero₂⟩ :=
    hbatch₂ Y NY hY hInv₁ hQ4₁ hF₁ hab₁ hdeep₁ (hFG n Y NY hK₁)
  refine ⟨.subtract, j₂, S₂, fun i => ⟨rfl, Or.inr (hk₂ i)⟩, hdisj₂, O₂, hO₂, hSO₂, hOB₂, fun Res₂ => ?_⟩
  have hInv3₂ := hInv123 m n b₂ hn Y NY hY hInv₁ j₂ S₂ hk₂ hdisj₂ O₂ hO₂ hOB₂ Res₂
  have hfr₂ : IsCompact (frontier Res₂.tail) :=
    isCompact_frontier_of_outside_band R hb₂ hdeep₁ (diff_eq_of_diff_eq Res₂.outside hOB₂)
  have hInv4₂ := inv4_of_batch_zero NY Res₂.neat Res₂.nested hfr₂
    i4SubtractionExcision_holds (hTraceH1 n Y NY j₂ S₂ hk₂ hdisj₂ O₂ Res₂) (hzero₂ Res₂)
  exact ⟨fun _ => hInv3₂.1 (by omega), fun _ => hInv3₂.2.1 (by omega),
    fun _ => hInv3₂.2.2.1 (by omega), fun _ => hInv4₂, fun hc => by omega⟩

/-- Anchored H1 assembly from the 3 remaining Stage 2 leaves (plugging into T1's `I4CAnchorH1`). -/
theorem h1Target_of_i3_i4ThreeLeaves_i5 (R : OriginalRealization U)
    (h3 : i3GeometryW R) (hTraceH1 : I4TraceH1Zero U) (hBatch : I4GeneratorBatchConnected R)
    (hInv123 : I4PreservesInv123 R) (h5 : i5GeometryW R) (hC : stagesMeetFrontier R) :
    H1Target R :=
  h1Target_of_i3_i4R22_i5_of_stagesMeetFrontier R h3
    (i4GeometryWR22_of_three_master_leaves R hTraceH1 hBatch hInv123) h5 hC

/-- Minimal single-handle Stage 2 leaf: kill ONE class `α ∈ H₂(X, ∂⁻_n X; ℤ)` on a connected-frontier
`InvUpTo 3` tail by a SINGLE (`j = 1`) smooth interior 2-handle (zero multi-handle disjointness,
zero `TraceH1` obligation, zero `Inv1–3` obligation!). -/
def I4SingleKillConnected (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ m n h : ℕ, 0 < n → ∃ b, h ≤ b ∧
    ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
      InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
      FrontierComponentsMeetSide U (minusSide n) X →
      X ⊆ {x | R.inputs.level (m + d) < R.function x} →
      {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∀ α : integralRelativeHomology 2 (minusBoundary n X),
        ∃ (S : Fin 1 → HandleSiteR2 X N .subtract),
          (S 0).k = 2 ∧ (S 0).placement = .interior ∧
          ∃ O : Set (W U), IsOpen O ∧ (S 0).disk ⊆ O ∧
            closure O ⊆ band R m b ∩ interiorStratum U ∧
            ∀ Res : HandleResultR2 X N .subtract S O,
              integralRelativeHomologyMap 2 (ContinuousMap.id X)
                (subset_minusBoundary_traceMinus n Res.nested) α = 0

/-- Relative Hurewicz surjection on connected-frontier `InvUpTo 3` tails (not in Mathlib or `DifferentialGeometry`). -/
def I4RelHurewiczSurj (U : Opens P) : Prop :=
  ∀ (n : ℕ) (X : Set (W U)) (_N : NeatFrontier U X), IsClosed X →
    InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
    FrontierComponentsMeetSide U (minusSide n) X →
    ∀ α : integralRelativeHomology 2 (minusBoundary n X),
      ∃ (g : C(closedBall (0 : Disk 2) 1, X))
        (hg : MapsTo g {v | v.val ∈ sphere (0 : Disk 2) 1} (minusBoundary n X))
        (c : integralRelativeHomology 2 ({v : closedBall (0 : Disk 2) 1 | v.val ∈ sphere (0 : Disk 2) 1} :
          Set (closedBall (0 : Disk 2) 1))),
        integralRelativeHomologyMap 2 g hg c = α

/-- Single smooth interior 2-handle realization of a continuous relative 2-disk on a connected-frontier tail. -/
def I4RealizeRelDisk (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ m n h : ℕ, 0 < n → ∃ b, h ≤ b ∧
    ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
      InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
      FrontierComponentsMeetSide U (minusSide n) X →
      X ⊆ {x | R.inputs.level (m + d) < R.function x} →
      {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∀ (g : C(closedBall (0 : Disk 2) 1, X))
        (hg : MapsTo g {v | v.val ∈ sphere (0 : Disk 2) 1} (minusBoundary n X))
        (c : integralRelativeHomology 2 ({v : closedBall (0 : Disk 2) 1 | v.val ∈ sphere (0 : Disk 2) 1} :
          Set (closedBall (0 : Disk 2) 1))),
        ∃ (S : Fin 1 → HandleSiteR2 X N .subtract),
          (S 0).k = 2 ∧ (S 0).placement = .interior ∧
          ∃ O : Set (W U), IsOpen O ∧ (S 0).disk ⊆ O ∧
            closure O ⊆ band R m b ∩ interiorStratum U ∧
            ∀ Res : HandleResultR2 X N .subtract S O,
              integralRelativeHomologyMap 2 (ContinuousMap.id X)
                (subset_minusBoundary_traceMinus n Res.nested)
                (integralRelativeHomologyMap 2 g hg c) = 0

theorem i4SingleKillConnected_of_hurewicz_realize (R : OriginalRealization U)
    (hHur : I4RelHurewiczSurj U) (hReal : I4RealizeRelDisk R) : I4SingleKillConnected R := by
  obtain ⟨d, hd⟩ := hReal
  refine ⟨d, fun m n h hn => ?_⟩
  obtain ⟨b, hb, hstep⟩ := hd m n h hn
  refine ⟨b, hb, fun X N hX hInv hQ4 hF hab hdp α => ?_⟩
  obtain ⟨g, hg, c, rfl⟩ := hHur n X N hX hInv hQ4 hF α
  exact hstep X N hX hInv hQ4 hF hab hdp g hg c

/-- STAGE 2 SINGLE-HANDLE CLOSURE: on ANY connected-frontier `InvUpTo 3` tail, `I4SingleKillConnected R`
ALONE (discharging `I4CompactH1FG`, `I4FiniteGenH2`, single-handle `I4TraceH1Zero`, single-handle
`InvUpTo 3`, `FrontierComponentsMeetSide`, and `i4SubtractionExcision_holds` UNCONDITIONALLY!)
drives `seqProg (stepW i4AllowedR22)` to `InvUpTo 4 n` via `r` sequential `j = 1` interior 2-handles! -/
theorem i4Stage2_seq_of_single_kill (R : OriginalRealization U) (hKill : I4SingleKillConnected R) :
    ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y →
      InvUpTo 3 n Y → ComponentsMeetFrontier U (minusSide n) Y →
      FrontierComponentsMeetSide U (minusSide n) Y →
      Y ⊆ {x | R.inputs.level (m + d) < R.function x} →
      ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ Y →
        ∃ b, h ≤ b ∧ seqProg (stepW i4AllowedR22) (band R m b) Y NY (fun Z _ => InvUpTo 4 n Z) := by
  classical
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun k => (R.inputs.lower k).trans (R.inputs.upper k))
  obtain ⟨d, hd⟩ := hKill
  refine ⟨d, fun m n hn Y NY hY hInv hQ4 hF habove h hdeep => ?_⟩
  have hFG : Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n Y)) :=
    i4FiniteGenH2_holds R n Y NY (isCompact_compactCompl_of_deep R hdeep)
  obtain ⟨s0, hs0⟩ := Module.finite_def.mp hFG
  let nextB : ℕ → ℕ := fun h' => (hd m n h' hn).choose
  have hnextB_ge (h' : ℕ) : h' ≤ nextB h' := (hd m n h' hn).choose_spec.1
  have hnextB_step (h' : ℕ) := (hd m n h' hn).choose_spec.2
  have hiter_le : ∀ r h', h' ≤ nextB^[r] h' := fun r => by
    induction r with
    | zero => intro h'; exact le_rfl
    | succ r ih => intro h'; rw [Function.iterate_succ_apply]; exact le_trans (hnextB_ge h') (ih (nextB h'))
  have hind : ∀ (r : ℕ) (h' : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
      InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
      FrontierComponentsMeetSide U (minusSide n) X →
      X ⊆ {x | R.inputs.level (m + d) < R.function x} →
      {x | R.inputs.level h' ≤ R.function x} ⊆ X →
      ∀ s : Finset (integralRelativeHomology 2 (minusBoundary n X)),
        s.card ≤ r → Submodule.span ℤ (s : Set (integralRelativeHomology 2 (minusBoundary n X))) = ⊤ →
        iterProg (stepW i4AllowedR22) r (band R m (nextB^[r] h')) X N (fun Z _ => InvUpTo 4 n Z) := by
    intro r
    induction r with
    | zero =>
      intro h' X N _ hI _ _ _ _ s hcard hspan
      have hse : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hsub : Subsingleton (integralRelativeHomology 2 (minusBoundary n X)) := ⟨fun a b => by
        have ha : a ∈ (⊤ : Submodule ℤ _) := trivial
        have hb : b ∈ (⊤ : Submodule ℤ _) := trivial
        rw [← hspan, hse, Finset.coe_empty, Submodule.span_empty] at ha hb
        simp only [Submodule.mem_bot] at ha hb; exact ha.trans hb.symm⟩
      exact invUpTo_four_of_three_and_four hI ((inv4_iff_minusBoundary n X).mpr hsub)
    | succ r ih =>
      intro h' X N hX hI hQ hFx hab hdp s hcard hspan
      by_cases hse : s = ∅
      · have hsub : Subsingleton (integralRelativeHomology 2 (minusBoundary n X)) := ⟨fun a b => by
          have ha : a ∈ (⊤ : Submodule ℤ _) := trivial
          have hb : b ∈ (⊤ : Submodule ℤ _) := trivial
          rw [← hspan, hse, Finset.coe_empty, Submodule.span_empty] at ha hb
          simp only [Submodule.mem_bot] at ha hb; exact ha.trans hb.symm⟩
        exact iterProg_i4R22_pad (r + 1) X N (InvUpTo 4 n)
          (invUpTo_four_of_three_and_four hI ((inv4_iff_minusBoundary n X).mpr hsub))
      · obtain ⟨g0, hg0⟩ := Finset.nonempty_iff_ne_empty.mpr hse
        let h1 := nextB h'
        let B := nextB^[r + 1] h'
        have hB_eq : B = nextB^[r] h1 := Function.iterate_succ_apply nextB r h'
        have hh1_le_B : h1 ≤ B := hB_eq ▸ hiter_le r h1
        obtain ⟨S, hk2, hpl, O, hO, hSO, hO_cl, hkill⟩ := hnextB_step h' X N hX hI hQ hFx hab hdp g0
        have hOB1 : O ⊆ band R m h1 := (subset_closure.trans hO_cl).trans inter_subset_left
        have hOB : O ⊆ band R m B := fun w hw =>
          ⟨(hOB1 hw).1, lt_of_lt_of_le (hOB1 hw).2 (hmono.monotone hh1_le_B)⟩
        have hOint : O ⊆ interiorStratum U := (subset_closure.trans hO_cl).trans inter_subset_right
        refine ⟨.subtract, 1, S, fun i => ⟨rfl, Or.inr (Subsingleton.elim i 0 ▸ hk2)⟩,
          fun i j hij => False.elim (hij (Subsingleton.elim i j)), O, hO,
          fun i => Subsingleton.elim i 0 ▸ hSO, hOB, fun Res => ?_⟩
        have hInv_new := invUpTo_three_of_single_interior_subtract R hX hpl hOB1 Res hI
        have hQ_new := single_interior_componentsMeetFrontier hOint Res hQ
        have hF_new := frontierComponentsMeetSide_of_single_interior_subtract N hpl Res hFx
        have hab_new : Res.tail ⊆ {x | R.inputs.level (m + d) < R.function x} := fun x hx => hab (Res.nested hx)
        have hdp_new : {x | R.inputs.level h1 ≤ R.function x} ⊆ Res.tail := fun x hx => by
          have hxO : x ∈ X \ O := ⟨hdp (le_trans (hmono.monotone (hnextB_ge h')) hx), fun ho => not_lt_of_ge hx (hOB1 ho).2⟩
          rw [← Res.outside] at hxO; exact hxO.1
        have hfr_new : IsCompact (frontier Res.tail) :=
          (isCompact_compactCompl_of_deep R hdp_new).of_isClosed_subset isClosed_frontier
            (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
        have hexc := i4SubtractionExcision_holds n 2 X Res.tail N Res.neat Res.nested hfr_new
        let eExc : integralRelativeHomology 2 (minusBoundary n Res.tail) ≃ₗ[ℤ]
            integralRelativeHomology 2 (traceMinus n X Res.tail) := LinearEquiv.ofBijective _ hexc
        let qMap : integralRelativeHomology 2 (minusBoundary n X) →ₗ[ℤ]
            integralRelativeHomology 2 (minusBoundary n Res.tail) :=
          eExc.symm.toLinearMap.comp (integralRelativeHomologyMap 2 (ContinuousMap.id X)
            (subset_minusBoundary_traceMinus n Res.nested))
        have hq_surj : Surjective qMap :=
          eExc.symm.surjective.comp (h2_quotient_surjective_of_single_interior_two n N hpl hk2
            (hO_cl.trans inter_subset_right) Res)
        have hq_g0 : qMap g0 = 0 := by simp [qMap, hkill Res]
        let s' : Finset (integralRelativeHomology 2 (minusBoundary n Res.tail)) := (s.erase g0).image qMap
        have hcard' : s'.card ≤ r := by
          have h1' : s'.card ≤ (s.erase g0).card := Finset.card_image_le
          have h2' : (s.erase g0).card = s.card - 1 := Finset.card_erase_of_mem hg0
          have hpos : 0 < s.card := Finset.card_pos.mpr ⟨g0, hg0⟩
          omega
        have hspan' : Submodule.span ℤ (s' : Set (integralRelativeHomology 2 (minusBoundary n Res.tail))) = ⊤ := by
          apply top_unique; intro z _
          obtain ⟨y, rfl⟩ := hq_surj z
          have hy : y ∈ Submodule.span ℤ (s : Set (integralRelativeHomology 2 (minusBoundary n X))) := by rw [hspan]; trivial
          refine Submodule.span_induction
            (p := fun w _ => qMap w ∈ Submodule.span ℤ (s' : Set (integralRelativeHomology 2 (minusBoundary n Res.tail))))
            (fun w hw => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
            (fun w1 w2 _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
            (fun c w _ hw => by rw [qMap.map_smul]; exact Submodule.smul_mem _ c hw) hy
          by_cases hwg : w = g0
          · rw [hwg, hq_g0]; exact Submodule.zero_mem _
          · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hwg, hw⟩)))
        have hrec := ih h1 Res.tail Res.neat Res.closed hInv_new hQ_new hF_new hab_new hdp_new s' hcard' hspan'
        exact iterProg_stepW_mono (by rw [Function.iterate_succ_apply]) (fun _ _ h => h) hrec
  exact ⟨nextB^[s0.card] h, hiter_le s0.card h, s0.card,
    hind s0.card h Y NY hY hInv hQ4 hF habove hdeep s0 le_rfl hs0⟩

theorem i4Stage2_seq_of_hurewicz_realize (R : OriginalRealization U)
    (hHur : I4RelHurewiczSurj U) (hReal : I4RealizeRelDisk R) :
    ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y →
      InvUpTo 3 n Y → ComponentsMeetFrontier U (minusSide n) Y →
      FrontierComponentsMeetSide U (minusSide n) Y →
      Y ⊆ {x | R.inputs.level (m + d) < R.function x} →
      ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ Y →
        ∃ b, h ≤ b ∧ seqProg (stepW i4AllowedR22) (band R m b) Y NY (fun Z _ => InvUpTo 4 n Z) :=
  i4Stage2_seq_of_single_kill R (i4SingleKillConnected_of_hurewicz_realize R hHur hReal)

end Poincare4D.H1.Handle.I4C
