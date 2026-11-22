import I4CStage15Run1

/-! T2 PROVED UNCONDITIONALLY: Stage 1.5 arch removal with connected `frontierSide` (`I4CArchFreeStage15`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Stage 1.5 half 1-handle loop merging `frontierSide s Y` to ≤ 1 component (yielding both
`Subsingleton (ConnectedComponents (frontierSide s Z))` and `I4ArchFree s Z`). -/
theorem stage15_run_half (R : OriginalRealization U) (m n b₁ r_final : ℕ) (X : Set (W U)) :
    let s := minusSide n
    ∀ k : ℕ, ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y → Y ⊆ X →
      frontier Y ⊆ band R m b₁ → Y \ band R m b₁ = X \ band R m b₁ →
      InvUpTo 3 n Y → ComponentsMeetFrontier U s Y → FrontierComponentsMeetSide U s Y →
      H2GenBound n r_final Y → {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y →
      (∀ a b : frontierSide s Y, JoinedIn (Y ∩ sideSet U s ∩ band R m b₁) a.val b.val) →
      (∀ b₂, b₁ ≤ b₂ → BandRelPi1From s (band R m b₁) (band R m b₂) X → BandRelPi1From s (band R m b₁) (band R m b₂) Y) →
      Nat.card (ConnectedComponents (frontierSide s Y)) ≤ k →
      iterProg (stepW i4AllowedR22) k (band R m b₁) Y NY
        (fun Z _ => IsClosed Z ∧ Z ⊆ X ∧ frontier Z ⊆ band R m b₁ ∧ Z \ band R m b₁ = X \ band R m b₁ ∧
          InvUpTo 3 n Z ∧ ComponentsMeetFrontier U s Z ∧ FrontierComponentsMeetSide U s Z ∧
          Subsingleton (ConnectedComponents (frontierSide s Z)) ∧
          I4ArchFree s Z ∧ H2GenBound n r_final Z ∧ {x | R.inputs.level b₁ ≤ R.function x} ⊆ Z ∧
          ∀ b₂, b₁ ≤ b₂ → BandRelPi1From s (band R m b₁) (band R m b₂) X → BandRelPi1From s (band R m b₁) (band R m b₂) Z) := by
  intro s k; induction k with
  | zero =>
    intro Y NY hY hYX hfrY hdiff hI hQ hF hBnd hdp _ hBR hle
    have hKY : IsCompact (frontier Y) := (isCompact_compactCompl_of_deep R hdp).of_isClosed_subset isClosed_frontier
      (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
    have hfin : Finite (ConnectedComponents (frontierSide s Y)) := frontierSide_finite_components NY s hKY
    have h0 : Nat.card (ConnectedComponents (frontierSide s Y)) = 0 := Nat.eq_zero_of_le_zero hle
    have : IsEmpty (ConnectedComponents (frontierSide s Y)) := by
      rw [Nat.card_eq_zero] at h0; exact isEmpty_coe_sort.mp (h0.resolve_right (not_infinite_iff_finite.mpr hfin))
    exact ⟨hY, hYX, hfrY, hdiff, hI, hQ, hF, ⟨fun c => isEmptyElim c⟩, fun c => isEmptyElim c, hBnd, hdp, hBR⟩
  | succ k ih =>
    intro Y NY hY hYX hfrY hdiff hI hQ hF hBnd hdp hJs hBR hle
    by_cases hsub : Subsingleton (ConnectedComponents (frontierSide s Y))
    · exact iterProg_i4R22_pad (k + 1) Y NY _ ⟨hY, hYX, hfrY, hdiff, hI, hQ, hF, hsub, fun _ _ _ => hsub.allEq _ _, hBnd, hdp, hBR⟩
    · have hnot : ∃ c1 c2 : ConnectedComponents (frontierSide s Y), c1 ≠ c2 := by
        by_contra hall; push Not at hall; exact hsub ⟨hall⟩
      obtain ⟨c1, c2, h12⟩ := hnot
      obtain ⟨a, rfl⟩ := cc_exists_mk c1; obtain ⟨b, rfl⟩ := cc_exists_mk c2
      have hne : a.val ≠ b.val := fun heq => h12 (congrArg ConnectedComponents.mk (Subtype.ext heq))
      obtain ⟨A, hpA, hAsupp, ha_eq, hb_eq⟩ :=
        exists_half_arcRequest_of_joined NY (isOpen_band R m b₁) (hfrY a.property.1) (hfrY b.property.1) hne (hJs a b)
      obtain ⟨S0, hk1, hpl, hdisk, haF, hbF, hjoin_ends⟩ := singleHalfOneSite_of_arcRequest NY A hpA
      let S : Fin 1 → HandleSiteR2 Y NY .subtract := fun _ => S0
      have hcomp_disk : IsCompact S0.disk := by
        have hdom : coreDom S0.placement S0.k = closedBall (0 : Disk S0.k) 1 := by rw [hpl]; rfl
        change IsCompact (S0.core '' coreDom S0.placement S0.k); rw [hdom]; exact (isCompact_closedBall 0 1).image S0.smooth.continuous
      have : LocallyCompactSpace (W U) := ActualImprovedCompactEndComponents.actual_locallyCompactSpace
      obtain ⟨O, hO_open, hdisk_O, hO_cl, -⟩ :=
        exists_open_between_and_isCompact_closure hcomp_disk (isOpen_band R m b₁) (hAsupp ▸ hdisk)
      have hOB : O ⊆ band R m b₁ := subset_closure.trans hO_cl
      refine ⟨.subtract, 1, S, fun _ => ⟨rfl, Or.inl hk1⟩, fun i j hij => False.elim (hij (Subsingleton.elim i j)),
        O, hO_open, fun _ => hdisk_O, hOB, fun Res => ?_⟩
      have hdp_new : {x | R.inputs.level b₁ ≤ R.function x} ⊆ Res.tail := fun x hx => by
        have hxO : x ∈ Y \ O := ⟨hdp hx, fun ho => not_lt_of_ge hx (hOB ho).2⟩; rw [← Res.outside] at hxO; exact hxO.1
      have hKY : IsCompact (frontier Y) := (isCompact_compactCompl_of_deep R hdp).of_isClosed_subset isClosed_frontier
        (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
      have hKZ : IsCompact (frontier Res.tail) := (isCompact_compactCompl_of_deep R hdp_new).of_isClosed_subset isClosed_frontier
        (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
      have hInv_new := invUpTo_three_of_single_half_one_subtract R hY hpl hk1 hOB Res hI
      have hne_fs : (frontierSide s Res.tail).Nonempty := by
        obtain ⟨f, _, _, _, hbF', _, _, hflat⟩ := cocore_half1_data Res.closed hpl hk1 (Res.cocore 0)
        let e0 : Disk 3 := PiLp.single 2 ⟨0, by decide⟩ (1 : ℝ)
        have he0S : e0 ∈ sphere (0 : Disk 3) 1 := by simp [e0, PiLp.norm_single]
        have hs' : (e0, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 :=
          mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg e0)]; exact mem_sphere_zero_iff_norm.mp he0S)
        exact ⟨f (e0, 0), hbF' ⟨(e0, 0), ⟨hs', sphere_subset_closedBall hs', (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩, hflat e0 (sphere_subset_closedBall he0S)⟩
      have hQ_new := componentsMeetFrontier_of_nonempty_frontierSide R Res.neat hInv_new hdp_new hne_fs
      have hF_new := frontierComponentsMeetSide_of_single_half_one NY hpl hk1 Res hF
      have hBnd_new := h2GenBound_of_single_half_one n r_final NY hpl hk1 Res hKZ hBnd
      obtain ⟨hfr_new, hJs_new⟩ := band_side_joined_of_single_half_one NY (isOpen_band R m b₁) hfrY hJs hpl hk1 hO_cl Res
      have hBR_new : ∀ b₂, b₁ ≤ b₂ → BandRelPi1From s (band R m b₁) (band R m b₂) X →
          BandRelPi1From s (band R m b₁) (band R m b₂) Res.tail := fun b₂ hb₂ hBX =>
        bandRelPi1From_of_single_half_one NY (isOpen_band R m b₂) hfrY (hBR b₂ hb₂ hBX) hpl hk1 hO_cl Res
      have hlt_fs : Nat.card (ConnectedComponents (frontierSide s Res.tail)) < Nat.card (ConnectedComponents (frontierSide s Y)) := by
        refine frontierSide_card_lt_of_single_half_one_connect NY hKY hpl hk1 Res hKZ h12 ?_
        have h1 : (⟨A.source, Or.inl haF⟩ : (frontierSide s Y ∪ S0.disk : Set (W U))) = ⟨a.val, Or.inl a.property⟩ := Subtype.ext ha_eq
        have h2 : (⟨A.target, Or.inl hbF⟩ : (frontierSide s Y ∪ S0.disk : Set (W U))) = ⟨b.val, Or.inl b.property⟩ := Subtype.ext hb_eq
        exact h1 ▸ h2 ▸ hjoin_ends
      exact ih Res.tail Res.neat Res.closed (Res.nested.trans hYX) hfr_new (diff_eq_step hOB hdiff Res.outside)
        hInv_new hQ_new hF_new hBnd_new hdp_new hJs_new hBR_new (by omega)

/-- Stronger Stage 1 + 1.5 theorem: achieves connected `frontierSide (minusSide n) Y` (implying `I4ArchFree`)
together with every R23 invariant. -/
theorem i4Stage1ArchFree_connectedFrontierSide (R : OriginalRealization U) :
    ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
      InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
      X ⊆ {x | R.inputs.level m < R.function x} →
      ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
        ∃ b₁ r L₁ : ℕ, h ≤ b₁ ∧ iterProg (stepW i4AllowedR22) L₁ (band R m b₁) X N
          (fun Y _ => IsClosed Y ∧ Y ⊆ X ∧ frontier Y ⊆ band R m b₁ ∧
            Y \ band R m b₁ = X \ band R m b₁ ∧
            InvUpTo 3 n Y ∧ ComponentsMeetFrontier U (minusSide n) Y ∧
            FrontierComponentsMeetSide U (minusSide n) Y ∧
            Subsingleton (ConnectedComponents (frontierSide (minusSide n) Y)) ∧
            I4ArchFree (minusSide n) Y ∧
            H2GenBound n r Y ∧
            {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y ∧
            ∀ b₂, b₁ ≤ b₂ → BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) X →
              BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Y) := by
  intro m n _ X N hX hInv hQ4 habove h hdeep
  let s := minusSide n
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun k => (R.inputs.lower k).trans (R.inputs.upper k))
  have hFG : Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n X)) :=
    i4FiniteGenH2_holds R n X N (isCompact_compactCompl_of_deep R hdeep)
  obtain ⟨s0, hs0⟩ := Module.finite_def.mp hFG
  obtain ⟨b₁, hb₁, hfrX, hJX, hJXs⟩ := stage15_pick_band R m n N hX hInv habove h hdeep
  have hdeep1 : {x | R.inputs.level b₁ ≤ R.function x} ⊆ X := fun x hx => hdeep (le_trans (hmono.monotone hb₁) hx)
  let L_int := isoCount s X
  let r_final := s0.card + 2 * L_int
  let L_half := Nat.card (ConnectedComponents (frontierSide s X))
  refine ⟨b₁, r_final, L_int + L_half, hb₁, iterProg_stepW_bind
    (stage15_run_interior R m n b₁ X L_int s0.card X N hX Subset.rfl hfrX rfl hInv hQ4 hdeep1 hJX hJXs rfl ⟨s0, le_rfl, hs0⟩ (fun _ _ h => h) le_rfl) ?_⟩
  intro Y NY ⟨hY, hYX, hfrY, hdiff, hI, hQ, hF, hBnd, hdp, hJs, hfsEq, hBR⟩
  exact stage15_run_half R m n b₁ r_final X L_half Y NY hY hYX hfrY hdiff hI hQ hF hBnd hdp hJs hBR (by rw [hfsEq])

end Poincare4D.H1.Handle.I4C
