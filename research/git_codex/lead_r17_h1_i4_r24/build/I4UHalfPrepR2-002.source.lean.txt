import I4UFrontierRelPi1Half
import I4UHalfPrepRetract

/-!
# Rule 3.5 Fixed-Band Repair of Step-1 Leaf & R24 Stage-2 Assembly (`I4UHalfPrepR2`)

Repairs the top-of-band `b₁ = b₂` structural obstruction found in T1 against
`I4T.I4Stage2ConnectedHalfPrepLeaf` by replacing `Stage2BandState` with the fixed-band invariant
`Stage2FixedBandState` (built on `FrontierRelPi1InBand`), while keeping the frozen targets
`I4T.I4Stage2ConnectedR24 R` and `I4C.i4GeometryWR22 R` completely unchanged.

Proves UNCONDITIONALLY (standard axioms only):
1. `i4Stage2ConnectedR24_of_half_prep_leaf_R2`: compiles Step 2 cleanly inside fixed `band R m b₂`
   using `frontierRelPi1InBand_of_single_interior_two` (`L₂ = 2 * r`).
2. `i4GeometryWR22_of_half_prep_leaf_R2`: reduces frozen `I4C.i4GeometryWR22 R` to
   `I4Stage2ConnectedHalfPrepLeafR2 R`.
3. `exists_anchored_r24_half_prep_R2`: Rule 3.5(a) non-vacuity on anchored realizations.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4U
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I4T
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Fixed-band inductive state for R24 Stage 2 (replaces `Stage2BandState` under Rule 3.5,
eliminating the `b₁ = b₂` forcing obstruction while preserving the full paired-square supplier). -/
def Stage2FixedBandState (R : OriginalRealization U) (m n b₂ : ℕ) (Y : Set (W U)) : Prop :=
  originalTail R b₂ ⊆ Y ∧ I4ArchFree (minusSide n) Y ∧
    FrontierRelPi1InBand (minusSide n) (band R m b₂) Y

/-- Rule 3.5 repaired Step-1 leaf for R24 Stage 2: one `.half (minusSide n)` 1-handle batch inside
fixed `band R m b₂` places a nonzero class `g` onto a frontier-only 2-disk in
`band R m b₂ ∩ interiorStratum U`, preserving `ConnectedStage2Core` and `Stage2FixedBandState`
for EVERY `Res`. -/
def I4Stage2ConnectedHalfPrepLeafR2 (R : OriginalRealization U) : Prop :=
  ∀ (m n b₂ : ℕ), 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X),
    ConnectedStage2Core R m n X → Stage2FixedBandState R m n b₂ X →
    ∀ g : integralRelativeHomology 2 (minusBoundary n X), g ≠ 0 →
      ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract)
        (hhalf : ∀ i, (S i).placement = .half (minusSide n)),
        (∀ i, (S i).k = 1) ∧ Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
        ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ band R m b₂ ∧
          ∀ Res : HandleResultR2 X N .subtract S O,
            ConnectedStage2Core R m n Res.tail ∧
            Stage2FixedBandState R m n b₂ Res.tail ∧
            ∃ (hdeep : originalTail R b₂ ⊆ Res.tail) (f : C(UnitDisk, Res.tail)),
              (∀ z, (f z).val ∈ band R m b₂ ∩ interiorStratum U) ∧
              ∃ (hfF : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f z).val ∈ frontier Res.tail)
                (c : integralRelativeHomology 2 unitDiskBoundary),
                integralRelativeHomologyMap 2 f (fun z hz => Or.inl (hfF z hz)) c =
                  halfSubtractH2Equiv n N hhalf Res (isCompact_frontier_of_compactCompl
                    (isCompact_compactCompl_of_deep R (h := b₂) hdeep)) g

/-- Rule 3.5(b) Step-2 compilation: the repaired fixed-band Step-1 leaf implies the EXACT frozen
`I4T.I4Stage2ConnectedR24 R` with `L₂ = 2 * r`. -/
theorem i4Stage2ConnectedR24_of_half_prep_leaf_R2 (R : OriginalRealization U)
    (hPrep : I4Stage2ConnectedHalfPrepLeafR2 R) : I4T.I4Stage2ConnectedR24 R := by
  classical
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ fun k => (R.inputs.lower k).trans (R.inputs.upper k)
  intro m n b₁ b₂ r hn hbb
  have hRun : ∀ (k : ℕ) (X : Set (W U)) (N : NeatFrontier U X),
      ConnectedStage2Core R m n X → Stage2FixedBandState R m n b₂ X → H2GenBound n k X →
      iterProg (stepW i4AllowedR22) (2 * k) (band R m b₂) X N (fun Z _ => InvUpTo 4 n Z) := by
    intro k
    induction k with
    | zero =>
      intro X N hCore _ hGen
      exact stage2_zero_rank N hCore.2.2.1 hGen 0
    | succ k ih =>
      intro X N hCore hState ⟨s, hs, hspan⟩
      by_cases hSub : Subsingleton (integralRelativeHomology 2 (minusBoundary n X))
      · exact stage2_zero_rank N hCore.2.2.1 ((h2GenBound_zero_iff n X).mpr hSub) (2 * (k + 1))
      have hne : ∃ g ∈ s, g ≠ 0 := by
        by_contra hall; push Not at hall
        apply hSub; rw [← h2GenBound_zero_iff n X]
        refine ⟨∅, by simp, eq_top_iff.mpr fun v _ => ?_⟩
        have hv : v ∈ Submodule.span ℤ (s : Set (integralRelativeHomology 2 (minusBoundary n X))) := by
          rw [hspan]; exact Submodule.mem_top
        exact (Submodule.span_le.mpr fun x hx => by rw [hall x hx]; exact Submodule.zero_mem _) hv
      obtain ⟨g, hg, hg0⟩ := hne
      obtain ⟨j, S, hhalf, hk1, hdisj, O, hO, hSO, hOB, hRes1⟩ := hPrep m n b₂ hn X N hCore hState g hg0
      have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hlen]
      refine ⟨.subtract, j, S, fun i => ⟨rfl, Or.inl (hk1 i)⟩, hdisj, O, hO, hSO, hOB, fun Res₁ => ?_⟩
      obtain ⟨hCore1, hState1, hdeep1, f, hfO, hfF, c, hfg⟩ := hRes1 Res₁
      have hK1 := isCompact_compactCompl_of_deep R (h := b₂) hdeep1
      have hfrK1 := isCompact_frontier_of_compactCompl hK1
      let e := halfSubtractH2Equiv n N hhalf Res₁ hfrK1
      let s₁ := s.image e
      have hs₁ : s₁.card ≤ k + 1 := Finset.card_image_le.trans hs
      have hspan₁ : Submodule.span ℤ (s₁ : Set (integralRelativeHomology 2 (minusBoundary n Res₁.tail))) = ⊤ := by
        dsimp only [s₁]; rw [Finset.coe_image]
        change Submodule.span ℤ (e.toLinearMap '' (s : Set (integralRelativeHomology 2 (minusBoundary n X)))) = ⊤
        rw [← Submodule.map_span, hspan]
        exact eq_top_iff.mpr fun b _ => ⟨e.symm b, Submodule.mem_top, e.apply_symm_apply b⟩
      have hg₁ : e g ∈ s₁ := Finset.mem_image_of_mem e hg
      let O₂ := band R m b₂ ∩ interiorStratum U
      have hO₂ : IsOpen O₂ := (I4C.isOpen_band R m b₂).inter I5X.isOpen_interiorStratum
      obtain ⟨S₂, hk₂, hp₂, V, hV, hSV, hVcl, hKill⟩ :=
        single_interior_site_kills_filling_class R n Res₁.neat hCore1.1 hK1 hO₂ inter_subset_right f hfO hfF c
      have hV₂ : closure V ⊆ band R m b₂ := hVcl.trans inter_subset_left
      have hVI : closure V ⊆ interiorStratum U := hVcl.trans inter_subset_right
      have hVB₂ : V ⊆ band R m b₂ := subset_closure.trans hV₂
      have hVOI : V ⊆ interiorStratum U := subset_closure.trans hVI
      refine ⟨.subtract, 1, S₂, fun i => ⟨rfl, Or.inr (Subsingleton.elim i 0 ▸ hk₂)⟩,
        fun i i' h => False.elim (h (Subsingleton.elim i i')), V, hV,
        fun i => Subsingleton.elim i 0 ▸ hSV, hVB₂, fun Res₂ => ?_⟩
      have hdeep2 : originalTail R b₂ ⊆ Res₂.tail := fun x hx => by
        have hxV : x ∈ Res₁.tail \ V := ⟨hdeep1 hx, fun hv => not_lt_of_ge hx (hVB₂ hv).2⟩
        rw [← Res₂.outside] at hxV; exact hxV.1
      have hAF2 := archFree_of_single_interior_two Res₁.neat hp₂ hk₂ hVI Res₂ hState1.2.1
      have hFPi2 := frontierRelPi1InBand_of_single_interior_two Res₁.neat (I4C.isOpen_band R m b₂)
        hState1.2.2 hp₂ hk₂ hV₂ hVI Res₂
      have hFront2 := frontierComponentsMeetSide_of_single_interior_subtract Res₁.neat hp₂ Res₂ hCore1.2.2.2.2.1
      have hConn2 := connected_frontier_of_interior_subtract hVI Res₂ hCore1.2.2.2.2.2 hState1.2.1 hFront2
      have hK2 := isCompact_frontier_of_compactCompl (isCompact_compactCompl_of_deep R (h := b₂) hdeep2)
      have hKillG : integralRelativeHomologyMap 2 (ContinuousMap.id Res₁.tail)
          (subset_minusBoundary_traceMinus n Res₂.nested) (e g) = 0 := by
        rw [← hfg]; exact hKill Res₂
      have hGen2 : H2GenBound n k Res₂.tail :=
        h2GenBound_drop_of_single_interior_kill n Res₁.neat hp₂ hk₂ hVI Res₂ hK2 s₁ hs₁ hspan₁ hg₁ hKillG
      exact ih Res₂.tail Res₂.neat
        ⟨Res₂.closed, Res₂.nested.trans hCore1.2.1,
          invUpTo_three_of_single_interior_subtract R hCore1.1 hp₂ hVB₂ Res₂ hCore1.2.2.1,
          single_interior_componentsMeetFrontier hVOI Res₂ hCore1.2.2.2.1, hFront2, hConn2⟩
        ⟨hdeep2, hAF2, hFPi2⟩ hGen2
  refine ⟨2 * r, fun Y NY hY hAbove hfr hdeep hInv hMeet hFront hAF hConn hGen hPi => ?_⟩
  have hdeep2 : originalTail R b₂ ⊆ Y := fun x hx => hdeep (le_trans (hmono.monotone hbb) hx)
  exact hRun r Y NY ⟨hY, hAbove, hInv, hMeet, hFront, hConn⟩
    ⟨hdeep2, hAF, frontierRelPi1InBand_of_bandRelPi1From hfr hPi⟩ hGen

/-- Rule 3.5(b) full assembly: reduces frozen `I4C.i4GeometryWR22 R` to the repaired fixed-band
Step-1 leaf `I4Stage2ConnectedHalfPrepLeafR2 R`. -/
theorem i4GeometryWR22_of_half_prep_leaf_R2 (R : OriginalRealization U) :
    I4Stage2ConnectedHalfPrepLeafR2 R → I4C.i4GeometryWR22 R := fun hPrep =>
  I4T.i4GeometryWR22_of_stage1_stage2_R24 R (i4Stage1ConnectedR24_holds R)
    (i4Stage2ConnectedR24_of_half_prep_leaf_R2 R hPrep)

/-- Rule 3.5(a) non-vacuity of `I4Stage2ConnectedHalfPrepLeafR2` on anchored realizations. -/
theorem exists_anchored_r24_half_prep_R2
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
          I4T.I4Stage1ConnectedR24 R ∧
          (i3GeometryW R → I4Stage2ConnectedHalfPrepLeafR2 R → i5GeometryW R → H1Target R) := by
  obtain ⟨c, hc, U, R, init, meets, hasm⟩ := I4T.exists_anchored_r24_realization h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, init, meets, i4Stage1ConnectedR24_holds R, fun h3 hPrep h5 =>
    hasm h3 (i4Stage1ConnectedR24_holds R) (i4Stage2ConnectedR24_of_half_prep_leaf_R2 R hPrep) h5⟩

end Poincare4D.H1.Handle.I4U
