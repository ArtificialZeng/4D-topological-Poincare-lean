import I4CStage15Pick
import I4CIntOneH2

/-! Stage 1 interior 1-handle induction tracking `H2GenBound`, `frontierSide`, and `BandRelPi1From` (`I4CStage15Run1`). -/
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

/-- Stage 1 interior 1-handle loop eliminating isolated frontier components while preserving
`frontierSide s`, `BandRelPi1From`, `InvUpTo 3`, `ComponentsMeetFrontier`, and `H2GenBound`. -/
theorem stage15_run_interior (R : OriginalRealization U) (m n b₁ : ℕ) (X : Set (W U)) :
    let s := minusSide n
    ∀ k r_cur : ℕ, ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y → Y ⊆ X →
      frontier Y ⊆ band R m b₁ → Y \ band R m b₁ = X \ band R m b₁ →
      InvUpTo 3 n Y → ComponentsMeetFrontier U s Y → {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y →
      (∀ a b : frontier Y, JoinedIn (Y ∩ band R m b₁) a.val b.val) →
      (∀ a b : frontierSide s Y, JoinedIn (Y ∩ sideSet U s ∩ band R m b₁) a.val b.val) →
      frontierSide s Y = frontierSide s X → H2GenBound n r_cur Y →
      (∀ b₂, b₁ ≤ b₂ → BandRelPi1From s (band R m b₁) (band R m b₂) X → BandRelPi1From s (band R m b₁) (band R m b₂) Y) →
      isoCount s Y ≤ k →
      iterProg (stepW i4AllowedR22) k (band R m b₁) Y NY
        (fun Z _ => IsClosed Z ∧ Z ⊆ X ∧ frontier Z ⊆ band R m b₁ ∧ Z \ band R m b₁ = X \ band R m b₁ ∧
          InvUpTo 3 n Z ∧ ComponentsMeetFrontier U s Z ∧ FrontierComponentsMeetSide U s Z ∧
          H2GenBound n (r_cur + 2 * k) Z ∧ {x | R.inputs.level b₁ ≤ R.function x} ⊆ Z ∧
          (∀ a b : frontierSide s Z, JoinedIn (Z ∩ sideSet U s ∩ band R m b₁) a.val b.val) ∧
          frontierSide s Z = frontierSide s X ∧
          ∀ b₂, b₁ ≤ b₂ → BandRelPi1From s (band R m b₁) (band R m b₂) X → BandRelPi1From s (band R m b₁) (band R m b₂) Z) := by
  intro s k; induction k with
  | zero =>
    intro r_cur Y NY hY hYX hfrY hdiff hI hQ hdp _ hJs hfsEq hBnd hBR hle
    have hKY : IsCompact (frontier Y) := (isCompact_compactCompl_of_deep R hdp).of_isClosed_subset isClosed_frontier
      (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
    exact ⟨hY, hYX, hfrY, hdiff, hI, hQ, (isoCount_eq_zero_iff NY hKY).mp (Nat.eq_zero_of_le_zero hle),
      h2GenBound_mono (by omega) hBnd, hdp, hJs, hfsEq, hBR⟩
  | succ k ih =>
    intro r_cur Y NY hY hYX hfrY hdiff hI hQ hdp hJY hJs hfsEq hBnd hBR hle
    have hKY : IsCompact (frontier Y) := (isCompact_compactCompl_of_deep R hdp).of_isClosed_subset isClosed_frontier
      (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
    by_cases hF : FrontierComponentsMeetSide U s Y
    · exact iterProg_i4R22_pad (k + 1) Y NY _ ⟨hY, hYX, hfrY, hdiff, hI, hQ, hF,
        h2GenBound_mono (by omega) hBnd, hdp, hJs, hfsEq, hBR⟩
    · obtain ⟨c0, hc0⟩ := nonempty_iff_ne_empty.mpr (fun he => hF ((isolatedFrontierComps_eq_empty_iff hY).mp he))
      obtain ⟨a, ha_eq⟩ := cc_exists_mk c0
      have ha_iso : ConnectedComponents.mk a ∈ isolatedFrontierComps s Y := ha_eq.symm ▸ hc0
      have hq_side : ∃ q' : Y, q'.val ∈ sideSet U s := by
        cases hside : s
        · obtain ⟨q1, -⟩ := (hI.2.1 (by decide)).1.1 ⟨a.val, hY.frontier_subset a.property⟩; exact ⟨q1.val, hside.symm ▸ q1.property⟩
        · obtain ⟨q1, -⟩ := (hI.2.1 (by decide)).2.1 ⟨a.val, hY.frontier_subset a.property⟩; exact ⟨q1.val, hside.symm ▸ q1.property⟩
      obtain ⟨q', hq's⟩ := hq_side
      obtain ⟨bval, hbc, hbfr⟩ := hQ q'.val ⟨q'.property, hq's⟩
      let b : frontier Y := ⟨bval, hbfr⟩
      have hdiff_ab : ConnectedComponents.mk a ≠ ConnectedComponents.mk b := fun heq =>
        ha_iso b heq.symm (connectedComponentIn_subset _ _ hbc).2
      obtain ⟨A, hpA, hAsupp, _, _, hca, hcb⟩ :=
        exists_interior_arcRequest_of_joined NY (isOpen_band R m b₁) (hfrY a.property) (hfrY b.property) hdiff_ab (hJY a b)
      obtain ⟨S0, hk1, hpl, hdisk, hjoin_ends⟩ := singleInteriorOneSite_of_arcRequest NY A hpA
      let S : Fin 1 → HandleSiteR2 Y NY .subtract := fun _ => S0
      have hBint_open : IsOpen (band R m b₁ ∩ interiorStratum U) :=
        (isOpen_band R m b₁).inter ((isClosed_sideSet_uncond .bottom).union (isClosed_sideSet_uncond .top)).isOpen_compl
      have hcomp_disk : IsCompact S0.disk := by
        have hdom : coreDom S0.placement S0.k = closedBall (0 : Disk S0.k) 1 := by rw [hpl]; rfl
        change IsCompact (S0.core '' coreDom S0.placement S0.k); rw [hdom]; exact (isCompact_closedBall 0 1).image S0.smooth.continuous
      have : LocallyCompactSpace (W U) := ActualImprovedCompactEndComponents.actual_locallyCompactSpace
      obtain ⟨O, hO_open, hdisk_O, hO_cl, -⟩ :=
        exists_open_between_and_isCompact_closure hcomp_disk hBint_open (hdisk.trans hAsupp)
      have hOB : O ⊆ band R m b₁ := (subset_closure.trans hO_cl).trans inter_subset_left
      have hOint : O ⊆ interiorStratum U := (subset_closure.trans hO_cl).trans inter_subset_right
      refine ⟨.subtract, 1, S, fun _ => ⟨rfl, Or.inl hk1⟩, fun i j hij => False.elim (hij (Subsingleton.elim i j)),
        O, hO_open, fun _ => hdisk_O, hOB, fun Res => ?_⟩
      have hdp_new : {x | R.inputs.level b₁ ≤ R.function x} ⊆ Res.tail := fun x hx => by
        have hxO : x ∈ Y \ O := ⟨hdp hx, fun ho => not_lt_of_ge hx (hOB ho).2⟩; rw [← Res.outside] at hxO; exact hxO.1
      have hKZ : IsCompact (frontier Res.tail) := (isCompact_compactCompl_of_deep R hdp_new).of_isClosed_subset isClosed_frontier
        (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
      have hfs_new : frontierSide s Res.tail = frontierSide s Y := by
        ext w; constructor
        · rintro ⟨hfr, hws⟩
          have hnwO : w ∉ closure O := fun hc => (sideSet_disjoint_interiorStratum s).le_bot ⟨hws, (hO_cl hc).2⟩
          refine ⟨(neat_isClosed NY).frontier_eq.symm ▸ ⟨Res.nested (Res.closed.frontier_subset hfr), fun hwi => hfr.2 ?_⟩, hws⟩
          exact mem_interior.mpr ⟨interior Y ∩ (closure O)ᶜ, fun y ⟨hyi, hyc⟩ => by
            have hy : y ∈ Y \ O := ⟨interior_subset hyi, fun ho => hyc (subset_closure ho)⟩; rw [← Res.outside] at hy; exact hy.1,
            isOpen_interior.inter isClosed_closure.isOpen_compl, ⟨hwi, hnwO⟩⟩
        · rintro ⟨hfr, hws⟩; exact ⟨(single_interior_side_eq hOint Res s).2 ⟨hfr, hws⟩, hws⟩
      obtain ⟨hfr_new, hJ_new⟩ := band_frontier_joined_of_single_interior NY (isOpen_band R m b₁) hfrY hJY hpl (hO_cl.trans inter_subset_left) Res
      have hJs_new : ∀ u v : frontierSide s Res.tail, JoinedIn (Res.tail ∩ sideSet U s ∩ band R m b₁) u.val v.val := fun u v => by
        rw [(single_interior_side_eq hOint Res s).1]
        exact hJs ⟨u.val, hfs_new ▸ u.property⟩ ⟨v.val, hfs_new ▸ v.property⟩
      have hBnd_new : H2GenBound n (r_cur + 2) Res.tail :=
        h2GenBound_of_single_interior_one n r_cur NY hpl hk1 (hO_cl.trans inter_subset_right) Res hKZ hBnd
      have hBR_new : ∀ b₂, b₁ ≤ b₂ → BandRelPi1From s (band R m b₁) (band R m b₂) X →
          BandRelPi1From s (band R m b₁) (band R m b₂) Res.tail := fun b₂ hb₂ hBX =>
        bandRelPi1From_of_single_interior NY (isOpen_band R m b₂) hfrY (hBR b₂ hb₂ hBX) hpl
          (hO_cl.trans inter_subset_left) hOint Res
      have hlt_iso := isoCount_lt_of_single_interior_connect NY hKY hpl Res hKZ
        (hca.symm ▸ hcb.symm ▸ hdiff_ab) (hca.symm ▸ ha_iso) hjoin_ends
      have hrec := ih (r_cur + 2) Res.tail Res.neat Res.closed (Res.nested.trans hYX) hfr_new
        (diff_eq_step hOB hdiff Res.outside) (invUpTo_three_of_single_interior_subtract R hY hpl hOB Res hI)
        (single_interior_componentsMeetFrontier hOint Res hQ) hdp_new hJ_new hJs_new (hfs_new.trans hfsEq) hBnd_new hBR_new (by omega)
      exact iterProg_stepW_mono Subset.rfl (fun _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, h7, h2GenBound_mono (by omega) h8, h9, h10, h11, h12⟩) hrec

end Poincare4D.H1.Handle.I4C
