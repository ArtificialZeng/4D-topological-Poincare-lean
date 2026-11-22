import I4CAssembly
import H1I2Status

/-!
# Recommended minimal repair for H1-I4 (`I4CRepairR22`)

Widens `i4Allowed` from `m = .subtract ∧ k = 2` to `i4AllowedR22`: `m = .subtract ∧ (k = 1 ∨ k = 2)`.
Proves unconditionally:
1. `improveTarget_three_of_WR22` and `improveTargets_of_geometry_R22`: the consumer
   `improveTargets_of_geometry` goes through with the EXACT SAME `stagesMeetFrontier R`
   and `handleNeatTargetR2_holds .attach` (zero new hypotheses on stages or I2/I3/I5).
2. `clopenObstructionMap_eq_zero_of_frontierComponentsMeetSide`: once step 1 (subtracted
   1-handles) establishes `FrontierComponentsMeetSide`, no nonempty clopen interior frontier
   component exists and `clopenObstructionMap` vanishes identically.
3. `i4GeometryWR22_of_two_stage_leaves`: 2-step `seqProg` reduction of `i4GeometryWR22 R`
   (step 1: `k = 1` tunneling; step 2: obstruction-free `k = 2` subtraction), reusing all
   five unconditionally proved leaves from `I4CAssembly`.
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

/-- Minimal repair of `i4Allowed`: allow subtracted 1-handles (to tunnel isolated interior
frontier components to `V_s`) as well as subtracted 2-handles. -/
def i4AllowedR22 (m : Mode) (_p : Placement) (k : ℕ) : Prop := m = .subtract ∧ (k = 1 ∨ k = 2)

/-- Official and weak I4 geometry under the minimal repair `i4AllowedR22`. -/
def i4GeometryR22 (R : OriginalRealization U) : Prop :=
  improvementGeometryIf R 3 (fun n X => ComponentsMeetFrontier U (minusSide n) X)
    (seqProg (stepR2 i4AllowedR22))

def i4GeometryWR22 (R : OriginalRealization U) : Prop :=
  improvementGeometryIf R 3 (fun n X => ComponentsMeetFrontier U (minusSide n) X)
    (seqProg (stepW i4AllowedR22))

/-- Repaired consumer: `improveTarget R 3` from UNCHANGED `stagesMeetFrontier R` and `i4GeometryWR22 R`. -/
theorem improveTarget_three_of_WR22 (R : OriginalRealization U)
    (hC : stagesMeetFrontier R) (hG : i4GeometryWR22 R) : improveTarget R 3 :=
  improveTarget_of_geometryIf R 3 _ _ (runs_seqR2 _)
    (fun m n X h hX => by
      show ComponentsMeetFrontier U (minusSide n) X
      rw [← minusSide_congr h]; exact hX)
    hC (improvementGeometryIf_mono (seqR2_of_seqW (handleNeatTargetR2_holds .attach) _) hG)

/-- All five H1 improvements under `i4GeometryWR22 R` with zero new hypotheses on I2, I3, I5, or Q4. -/
theorem improveTargets_of_geometry_R22 (R : OriginalRealization U) :
    i2GeometryW R → i3GeometryW R → i4GeometryWR22 R → i5GeometryW R →
      stagesMeetFrontier R → ∀ k, k < 5 → improveTarget R k := by
  intro g2 g3 g4 g5 hC k hk
  have h := handleNeatTargetR2_holds (U := U) .attach
  match k, hk with
  | 0, _ => exact improveTarget_zero_holds R
  | 1, _ => exact improveTarget_one_of_W R h g2
  | 2, _ => exact improveTarget_two_of_W R h g3
  | 3, _ => exact improveTarget_three_of_WR22 R hC g4
  | 4, _ => exact improveTarget_four_of_W R h g5

variable (U) in
/-- Every connected component of `frontier X` meets `X ∩ V_s` (achieved by Step 1 `k = 1` tunneling). -/
def FrontierComponentsMeetSide (s : Side) (X : Set (W U)) : Prop :=
  ∀ x ∈ frontier X, (connectedComponentIn (frontier X) x ∩ (X ∩ sideSet U s)).Nonempty

/-- Under `FrontierComponentsMeetSide`, no nonempty clopen subset of `frontier X` lies in `interiorStratum U`. -/
theorem eq_empty_of_clopen_interior_of_frontierComponentsMeetSide {n : ℕ} {X C : Set (W U)}
    (hF : FrontierComponentsMeetSide U (minusSide n) X)
    (hC_sub : C ⊆ frontier X) (hC_clopen : IsClopen {x : frontier X | x.val ∈ C})
    (hC_int : C ⊆ interiorStratum U) : C = ∅ := by
  ext w
  simp only [mem_empty_iff_false, iff_false]
  intro hwC
  obtain ⟨y, hycomp, -, hyside⟩ := hF w (hC_sub hwC)
  have hpre : IsPreconnected (connectedComponentIn (frontier X) w) :=
    isPreconnected_connectedComponentIn
  have hsubF : connectedComponentIn (frontier X) w ⊆ frontier X :=
    connectedComponentIn_subset _ _
  let K : Set (frontier X) := {z : frontier X | z.val ∈ connectedComponentIn (frontier X) w}
  have hK_conn : IsPreconnected K := by
    have heq : (Subtype.val : frontier X → W U) '' K = connectedComponentIn (frontier X) w := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hz; exact ⟨⟨z, hsubF hz⟩, hz, rfl⟩
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := K)).mp (heq ▸ hpre)
  have hK_sub : K ⊆ {z : frontier X | z.val ∈ C} := by
    intro z hz
    by_contra hnc
    obtain ⟨u, -, huC, hunC⟩ := hK_conn {u : frontier X | u.val ∈ C} {u : frontier X | u.val ∈ C}ᶜ
      hC_clopen.isOpen hC_clopen.isClosed.isOpen_compl
      (fun u _ => by by_cases hu : u.val ∈ C <;> [exact Or.inl hu; exact Or.inr hu])
      ⟨⟨w, hC_sub hwC⟩, mem_connectedComponentIn (hC_sub hwC), hwC⟩
      ⟨z, hz, hnc⟩
    exact hunC huC
  have hyC : y ∈ C := hK_sub (show (⟨y, hsubF hycomp⟩ : frontier X) ∈ K from hycomp)
  exact (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hyside, hC_int hyC⟩

/-- Hence `clopenObstructionMap` vanishes identically once `FrontierComponentsMeetSide` holds. -/
theorem clopenObstructionMap_eq_zero_of_frontierComponentsMeetSide (R : OriginalRealization U)
    {n : ℕ} {X C : Set (W U)} (hX : IsClosed X)
    (hF : FrontierComponentsMeetSide U (minusSide n) X)
    (hC_sub : C ⊆ frontier X) (hC_clopen : IsClopen {x : frontier X | x.val ∈ C})
    (hC_int : C ⊆ interiorStratum U) :
    clopenObstructionMap (clopen_in_minusBoundary (n := n) R hX hC_sub hC_clopen hC_int) = 0 := by
  have hCe : C = ∅ := eq_empty_of_clopen_interior_of_frontierComponentsMeetSide hF hC_sub hC_clopen hC_int
  have hEmpty : IsEmpty ({x : minusBoundary n X | x.val.val ∈ C} : Set (minusBoundary n X)) :=
    ⟨fun ⟨_, hx⟩ => by rw [hCe] at hx; exact hx⟩
  have hsub : Subsingleton (integralSingularHomology 1
      ({x : minusBoundary n X | x.val.val ∈ C} : Set (minusBoundary n X))) :=
    integralSingularHomology_subsingleton_of_totallyDisconnected 1 (by decide) _
  ext x
  simp only [clopenObstructionMap, LinearMap.comp_apply, LinearMap.zero_apply]
  have hz : clopenProjection1 (clopen_in_minusBoundary (n := n) R hX hC_sub hC_clopen hC_int)
      (integralRelativeConnecting 1 (minusBoundary n X) x) = 0 := hsub.allEq _ 0
  rw [hz, map_zero]

/-- Step 1 leaf for `i4GeometryWR22`: subtract a disjoint batch of `k = 1` handles in `band R m b`
to tunnel isolated interior frontier components to `V_s`, preserving `InvUpTo 3`, `ComponentsMeetFrontier`,
and establishing `FrontierComponentsMeetSide`. -/
def I4TunnelIsolatedFrontier (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
    X ⊆ {x | R.inputs.level (m + d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ b₁, h ≤ b₁ ∧ ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract),
        (∀ i, (S i).k = 1) ∧ Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
        ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ band R m b₁ ∧
          ∀ Res : HandleResultR2 X N .subtract S O,
            InvUpTo 3 n Res.tail ∧ ComponentsMeetFrontier U (minusSide n) Res.tail ∧
            FrontierComponentsMeetSide U (minusSide n) Res.tail

/-- Obstruction-free Step 2 leaf for `i4GeometryWR22`: same as `I4GeneratorBatch R`,
but ONLY on tails satisfying `FrontierComponentsMeetSide` (where relative Hurewicz holds),
with band upper bound `b` depending only on `(m, n, h)`. -/
def I4GeneratorBatchConnected (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ m n h : ℕ, 0 < n → ∃ b, h ≤ b ∧
    ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
      InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
      FrontierComponentsMeetSide U (minusSide n) X →
      X ⊆ {x | R.inputs.level (m + d) < R.function x} →
      {x | R.inputs.level h ≤ R.function x} ⊆ X →
      Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n X)) →
        ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract),
          (∀ i, (S i).k = 2) ∧ Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
          ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ band R m b ∧
            ∀ Res : HandleResultR2 X N .subtract S O,
              integralRelativeHomologyMap 2 (ContinuousMap.id X)
                (subset_minusBoundary_traceMinus n Res.nested) = 0

/-- 2-step (`L = 2`) reduction of the repaired `i4GeometryWR22 R`, reusing all 5 proved leaves. -/
theorem i4GeometryWR22_of_two_stage_leaves (R : OriginalRealization U)
    (hH1 : I4CompactH1FG U) (hTraceH1 : I4TraceH1Zero U)
    (hTunnel : I4TunnelIsolatedFrontier R) (hBatch : I4GeneratorBatchConnected R)
    (hInv123 : I4PreservesInv123 R) : i4GeometryWR22 R := by
  have hFG : I4FiniteGenH2 R := i4FiniteGenH2_of_compactH1FG R hH1
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun k => (R.inputs.lower k).trans (R.inputs.upper k))
  obtain ⟨d₁, hd₁⟩ := hTunnel
  obtain ⟨d₂, hd₂⟩ := hBatch
  refine ⟨max d₁ d₂, fun m n hn X N hX hInv hQ4 habove h hdeep => ?_⟩
  have hab1 : X ⊆ {x | R.inputs.level (m + d₁) < R.function x} := fun x hx =>
    lt_of_le_of_lt (hmono.monotone (Nat.add_le_add_left (le_max_left d₁ d₂) m)) (habove hx)
  obtain ⟨b₁, hb₁, j₁, S₁, hk₁, hdisj₁, O₁, hO₁, hSO₁, hOB₁, hRes₁⟩ :=
    hd₁ m n hn X N hX hInv hQ4 hab1 h hdeep
  obtain ⟨b₂, hb₂, hbatch₂⟩ := hd₂ m n b₁ hn
  have hO₁_b₂ : O₁ ⊆ band R m b₂ := fun x hx =>
    ⟨(hOB₁ hx).1, lt_of_lt_of_le (hOB₁ hx).2 (hmono.monotone hb₂)⟩
  refine ⟨b₂, le_trans hb₁ hb₂, 2, .subtract, j₁, S₁, fun i => ⟨rfl, Or.inl (hk₁ i)⟩,
    hdisj₁, O₁, hO₁, hSO₁, hO₁_b₂, ?_⟩
  intro Res₁
  obtain ⟨hInv₁, hQ4₁, hF₁⟩ := hRes₁ Res₁
  have hab₂ : Res₁.tail ⊆ {x | R.inputs.level (m + d₂) < R.function x} := fun x hx =>
    lt_of_le_of_lt (hmono.monotone (Nat.add_le_add_left (le_max_right d₁ d₂) m))
      (habove (Res₁.nested hx))
  have hdeep₁ : {x | R.inputs.level b₁ ≤ R.function x} ⊆ Res₁.tail := fun x hx => by
    have hout := diff_eq_of_diff_eq Res₁.outside hOB₁
    have hxX : x ∈ X \ band R m b₁ :=
      ⟨hdeep (le_trans (hmono.monotone hb₁) hx), fun hb => not_lt_of_ge hx hb.2⟩
    rw [← hout] at hxX; exact hxX.1
  have hK₁ : IsCompact (compactCompl Res₁.tail) :=
    isCompact_compactCompl_of_deep R hdeep₁
  obtain ⟨j₂, S₂, hk₂, hdisj₂, O₂, hO₂, hSO₂, hOB₂, hzero₂⟩ :=
    hbatch₂ Res₁.tail Res₁.neat Res₁.closed hInv₁ hQ4₁ hF₁ hab₂ hdeep₁ (hFG n Res₁.tail Res₁.neat hK₁)
  refine ⟨.subtract, j₂, S₂, fun i => ⟨rfl, Or.inr (hk₂ i)⟩, hdisj₂, O₂, hO₂, hSO₂, hOB₂, ?_⟩
  intro Res₂
  have hInv3₂ := hInv123 m n b₂ hn Res₁.tail Res₁.neat Res₁.closed hInv₁ j₂ S₂ hk₂ hdisj₂ O₂ hO₂ hOB₂ Res₂
  have hfr₂ : IsCompact (frontier Res₂.tail) :=
    isCompact_frontier_of_outside_band R hb₂ hdeep₁ (diff_eq_of_diff_eq Res₂.outside hOB₂)
  have hInv4₂ := inv4_of_batch_zero Res₁.neat Res₂.neat Res₂.nested hfr₂
    i4SubtractionExcision_holds (hTraceH1 n Res₁.tail Res₁.neat j₂ S₂ hk₂ hdisj₂ O₂ Res₂) (hzero₂ Res₂)
  exact ⟨fun _ => hInv3₂.1 (by omega), fun _ => hInv3₂.2.1 (by omega),
    fun _ => hInv3₂.2.2.1 (by omega), fun _ => hInv4₂, fun hc => by omega⟩

end Poincare4D.H1.Handle.I4C
