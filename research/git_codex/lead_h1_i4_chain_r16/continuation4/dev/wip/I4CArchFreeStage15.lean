import I4CBandRelPi1
import I4CIntOneH2
import I4CTunnelStage1

/-! T2 PROVED UNCONDITIONALLY: Stage 1 + 1.5 arch removal (`I4CArchFreeStage15`). -/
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

private lemma h2GenBound_mono {n r₁ r₂ : ℕ} {Y : Set (W U)} (hle : r₁ ≤ r₂) (h : H2GenBound n r₁ Y) :
    H2GenBound n r₂ Y := let ⟨s, hc, hs⟩ := h; ⟨s, le_trans hc hle, hs⟩

private lemma componentsMeetFrontier_of_nonempty_frontierSide (R : OriginalRealization U)
    {n b : ℕ} {Y : Set (W U)} (NY : NeatFrontier U Y) (hInv : InvUpTo 3 n Y)
    (hdp : {x | R.inputs.level b ≤ R.function x} ⊆ Y)
    (hne : (frontierSide (minusSide n) Y).Nonempty) :
    ComponentsMeetFrontier U (minusSide n) Y := by
  obtain ⟨y0, hy0fr, hy0s⟩ := hne
  have hy0Y : y0 ∈ Y := (neat_isClosed NY).frontier_subset hy0fr
  have hjoinY := H1I2.neat_all_joined R NY (hInv.1 (by decide)) b hdp
  have hEnd : EndComponents (sideSet U (minusSide n)) Y := by
    cases h : minusSide n <;> [exact (hInv.2.1 (by decide)).1; exact (hInv.2.1 (by decide)).2]
  intro x hx
  have hj : Joined (⟨⟨x, hx.1⟩, hx.2⟩ : {w : Y | w.val ∈ sideSet U (minusSide n)}) ⟨⟨y0, hy0Y⟩, hy0s⟩ :=
    hEnd.2 _ _ (hjoinY ⟨x, hx.1⟩ ⟨y0, hy0Y⟩)
  obtain ⟨p⟩ := hj
  let pS : Path (⟨x, hx⟩ : (Y ∩ sideSet U (minusSide n) : Set (W U))) ⟨y0, hy0Y, hy0s⟩ :=
    ⟨⟨fun t => ⟨(p t).val.val, (p t).val.property, (p t).property⟩,
      ((continuous_subtype_val.comp continuous_subtype_val).comp p.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun w : {z : Y | z.val ∈ sideSet U (minusSide n)} => w.val.val) p.source),
      Subtype.ext (congrArg (fun w : {z : Y | z.val ∈ sideSet U (minusSide n)} => w.val.val) p.target)⟩
  exact ⟨y0, (connectedComponentIn_eq_image hx).mpr ⟨⟨y0, hy0Y, hy0s⟩, pathComponent_subset_component _ ⟨pS⟩, rfl⟩, hy0fr⟩

private lemma diff_eq_step {X Y Z O B : Set (W U)} (hOB : O ⊆ B) (hYX : Y \ B = X \ B)
    (hout : Z \ O = Y \ O) : Z \ B = X \ B := by
  rw [← hYX]; ext w; constructor
  · rintro ⟨hwZ, hwB⟩; have hwO : w ∈ Z \ O := ⟨hwZ, fun ho => hwB (hOB ho)⟩; rw [hout] at hwO; exact ⟨hwO.1, hwB⟩
  · rintro ⟨hwY, hwB⟩; have hwO : w ∈ Y \ O := ⟨hwY, fun ho => hwB (hOB ho)⟩; rw [← hout] at hwO; exact ⟨hwO.1, hwB⟩

/-- T2 COMPLETE UNCONDITIONALLY: Stage 1 + 1.5 arch removal (`I4Stage1ArchFree R`), with ZERO open hypotheses! -/
theorem i4ArchFreeSeq_holds (R : OriginalRealization U) : I4Stage1ArchFree R := by
  intro m n hn X N hX hInv hQ4 habove h hdeep
  let s := minusSide n
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun k => (R.inputs.lower k).trans (R.inputs.upper k))
  have hKX : IsCompact (frontier X) :=
    (isCompact_compactCompl_of_deep R hdeep).of_isClosed_subset isClosed_frontier
      (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
  have hFG : Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n X)) :=
    i4FiniteGenH2_holds R n X N (isCompact_compactCompl_of_deep R hdeep)
  obtain ⟨s0, hs0⟩ := Module.finite_def.mp hFG
  have hH2_init : H2GenBound n s0.card X := ⟨s0, le_rfl, hs0⟩
  have hjoin_all : ∀ x y : X, Joined x y := H1I2.neat_all_joined R N (hInv.1 (by decide)) h hdeep
  have hEndX : EndComponents (sideSet U s) X := by
    cases hs_eq : s <;> [exact (hInv.2.1 (by decide)).1; exact (hInv.2.1 (by decide)).2]
  -- Pick `b₁ ≥ h` capturing `frontier X`, frontier connections in `X`, and `frontierSide s X` connections in `X ∩ V_s`!
  have hb1 : ∃ b₁, h ≤ b₁ ∧ frontier X ⊆ band R m b₁ ∧
      (∀ a b : frontier X, JoinedIn (X ∩ band R m b₁) a.val b.val) ∧
      (∀ a b : frontierSide s X, JoinedIn (X ∩ sideSet U s ∩ band R m b₁) a.val b.val) := by
    have hK_fr : ∃ K1 : Set (W U), IsCompact K1 ∧ frontier X ⊆ K1 ∧ K1 ⊆ X ∧
        ∀ a b : frontier X, JoinedIn (X ∩ K1) a.val b.val := by
      by_cases hne : (frontier X).Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have : Finite (ConnectedComponents (frontier X)) := frontier_finite_components N hKX
        let : Fintype (ConnectedComponents (frontier X)) := Fintype.ofFinite _
        let rep (c : ConnectedComponents (frontier X)) : frontier X := (cc_exists_mk c).choose
        have hrep (c) : ConnectedComponents.mk (rep c) = c := (cc_exists_mk c).choose_spec
        have hpath (c) : ∃ γ : Path x0 (rep c).val, range γ ⊆ X := by
          obtain ⟨γ⟩ := hjoin_all ⟨x0, hX.frontier_subset hx0⟩ ⟨(rep c).val, hX.frontier_subset (rep c).property⟩
          exact ⟨γ.map continuous_subtype_val, by rintro _ ⟨t, rfl⟩; exact (γ t).property⟩
        choose γ hγX using hpath
        let K1 : Set (W U) := frontier X ∪ ⋃ c, range (γ c)
        let : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected N
        refine ⟨K1, hKX.union (isCompact_iUnion fun c => isCompact_range (γ c).continuous), subset_union_left,
          union_subset hX.frontier_subset (iUnion_subset fun c => hγX c), fun a b => ?_⟩
        have hto (u : frontier X) : JoinedIn (X ∩ K1) u.val (rep (ConnectedComponents.mk u)).val := by
          obtain ⟨p⟩ := (connectedComponent_eq_iff_joined u _).mp (ConnectedComponents.coe_eq_coe.mp (hrep _).symm)
          exact ⟨p.map continuous_subtype_val, fun t => ⟨hX.frontier_subset (p t).property, Or.inl (p t).property⟩⟩
        have hxr (c) : JoinedIn (X ∩ K1) x0 (rep c).val :=
          ⟨γ c, fun t => ⟨hγX c (mem_range_self t), Or.inr (mem_iUnion.mpr ⟨c, mem_range_self t⟩)⟩⟩
        exact (hto a).trans ((hxr _).symm.trans ((hxr _).trans (hto b).symm))
      · exact ⟨∅, isCompact_empty, fun w hw => False.elim (hne ⟨w, hw⟩), empty_subset _, fun a => False.elim (hne ⟨a.val, a.property⟩)⟩
    have hK_side : ∃ K2 : Set (W U), IsCompact K2 ∧ frontierSide s X ⊆ K2 ∧ K2 ⊆ X ∩ sideSet U s ∧
        ∀ a b : frontierSide s X, JoinedIn (X ∩ sideSet U s ∩ K2) a.val b.val := by
      by_cases hne : (frontierSide s X).Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have : Finite (ConnectedComponents (frontierSide s X)) := frontierSide_finite_components N s hKX
        let : Fintype (ConnectedComponents (frontierSide s X)) := Fintype.ofFinite _
        let rep (c : ConnectedComponents (frontierSide s X)) : frontierSide s X := (cc_exists_mk c).choose
        have hrep (c) : ConnectedComponents.mk (rep c) = c := (cc_exists_mk c).choose_spec
        have hpath (c) : ∃ γ : Path x0 (rep c).val, range γ ⊆ X ∩ sideSet U s := by
          obtain ⟨γ⟩ := hEndX.2 ⟨⟨x0, hX.frontier_subset hx0.1⟩, hx0.2⟩
            ⟨⟨(rep c).val, hX.frontier_subset (rep c).property.1⟩, (rep c).property.2⟩
            (hjoin_all ⟨x0, hX.frontier_subset hx0.1⟩ ⟨(rep c).val, hX.frontier_subset (rep c).property.1⟩)
          exact ⟨γ.map (continuous_subtype_val.comp continuous_subtype_val), by rintro _ ⟨t, rfl⟩; exact ⟨(γ t).val.property, (γ t).property⟩⟩
        choose γ hγS using hpath
        let K2 : Set (W U) := frontierSide s X ∪ ⋃ c, range (γ c)
        let : LocallyPathConnectedSpace (frontierSide s X) := frontierSide_locallyPathConnected N s
        refine ⟨K2, (hKX.inter_right (isClosed_sideSet_uncond s)).union (isCompact_iUnion fun c => isCompact_range (γ c).continuous),
          subset_union_left, union_subset (fun w hw => ⟨hX.frontier_subset hw.1, hw.2⟩) (iUnion_subset fun c => hγS c), fun a b => ?_⟩
        have hto (u : frontierSide s X) : JoinedIn (X ∩ sideSet U s ∩ K2) u.val (rep (ConnectedComponents.mk u)).val := by
          obtain ⟨p⟩ := (connectedComponent_eq_iff_joined u _).mp (ConnectedComponents.coe_eq_coe.mp (hrep _).symm)
          exact ⟨p.map continuous_subtype_val, fun t => ⟨⟨hX.frontier_subset (p t).property.1, (p t).property.2⟩, Or.inl (p t).property⟩⟩
        have hxr (c) : JoinedIn (X ∩ sideSet U s ∩ K2) x0 (rep c).val :=
          ⟨γ c, fun t => ⟨hγS c (mem_range_self t), Or.inr (mem_iUnion.mpr ⟨c, mem_range_self t⟩)⟩⟩
        exact (hto a).trans ((hxr _).symm.trans ((hxr _).trans (hto b).symm))
      · exact ⟨∅, isCompact_empty, fun w hw => False.elim (hne ⟨w, hw⟩), empty_subset _, fun a => False.elim (hne ⟨a.val, a.property⟩)⟩
    obtain ⟨K1, hK1, hfr1, hK1X, hJ1⟩ := hK_fr
    obtain ⟨K2, hK2, _, hK2S, hJ2⟩ := hK_side
    obtain ⟨b₁, hb₁, hlt⟩ := exists_level_gt_on_compact R (hK1.union hK2) h
    have hK1B : K1 ⊆ band R m b₁ := fun w hw => ⟨habove (hK1X hw), hlt w (Or.inl hw)⟩
    have hK2B : K2 ⊆ band R m b₁ := fun w hw => ⟨habove (hK2S hw).1, hlt w (Or.inr hw)⟩
    exact ⟨b₁, hb₁, hfr1.trans hK1B, fun a b => (hJ1 a b).mono (inter_subset_inter_right _ hK1B),
      fun a b => (hJ2 a b).mono (inter_subset_inter_right _ hK2B)⟩
  obtain ⟨b₁, hb₁, hfrX, hJX, hJXs⟩ := hb1
  have hdeep1 : {x | R.inputs.level b₁ ≤ R.function x} ⊆ X := fun x hx => hdeep (le_trans (hmono.monotone hb₁) hx)
  let L_int := isoCount s X
  let r_final := s0.card + 2 * L_int
  let L_half := Nat.card (ConnectedComponents (frontierSide s X))
  -- Stage 1 induction (interior 1-handles, preserving `frontierSide s Y = frontierSide s X`!)
  have hStage1 : ∀ k r_cur : ℕ, ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y → Y ⊆ X →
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
    intro k; induction k with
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
          · obtain ⟨q1, -⟩ := (hI.2.1 (by decide)).1.1 ⟨a.val, hY.frontier_subset a.property⟩; exact ⟨q1.val, q1.property⟩
          · obtain ⟨q1, -⟩ := (hI.2.1 (by decide)).2.1 ⟨a.val, hY.frontier_subset a.property⟩; exact ⟨q1.val, q1.property⟩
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
  -- Stage 1.5 induction (half 1-handles merging `frontierSide s Y` to ≤ 1 component!)
  have hStage15 : ∀ k : ℕ, ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y → Y ⊆ X →
      frontier Y ⊆ band R m b₁ → Y \ band R m b₁ = X \ band R m b₁ →
      InvUpTo 3 n Y → ComponentsMeetFrontier U s Y → FrontierComponentsMeetSide U s Y →
      H2GenBound n r_final Y → {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y →
      (∀ a b : frontierSide s Y, JoinedIn (Y ∩ sideSet U s ∩ band R m b₁) a.val b.val) →
      (∀ b₂, b₁ ≤ b₂ → BandRelPi1From s (band R m b₁) (band R m b₂) X → BandRelPi1From s (band R m b₁) (band R m b₂) Y) →
      Nat.card (ConnectedComponents (frontierSide s Y)) ≤ k →
      iterProg (stepW i4AllowedR22) k (band R m b₁) Y NY
        (fun Z _ => IsClosed Z ∧ Z ⊆ X ∧ frontier Z ⊆ band R m b₁ ∧ Z \ band R m b₁ = X \ band R m b₁ ∧
          InvUpTo 3 n Z ∧ ComponentsMeetFrontier U s Z ∧ FrontierComponentsMeetSide U s Z ∧
          I4ArchFree s Z ∧ H2GenBound n r_final Z ∧ {x | R.inputs.level b₁ ≤ R.function x} ⊆ Z ∧
          ∀ b₂, b₁ ≤ b₂ → BandRelPi1From s (band R m b₁) (band R m b₂) X → BandRelPi1From s (band R m b₁) (band R m b₂) Z) := by
    intro k; induction k with
    | zero =>
      intro Y NY hY hYX hfrY hdiff hI hQ hF hBnd hdp _ hBR hle
      have hKY : IsCompact (frontier Y) := (isCompact_compactCompl_of_deep R hdp).of_isClosed_subset isClosed_frontier
        (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
      have hfin : Finite (ConnectedComponents (frontierSide s Y)) := frontierSide_finite_components NY s hKY
      have h0 : Nat.card (ConnectedComponents (frontierSide s Y)) = 0 := Nat.eq_zero_of_le_zero hle
      have : IsEmpty (ConnectedComponents (frontierSide s Y)) := by
        rw [Nat.card_eq_zero] at h0; exact isEmpty_coe_sort.mp (h0.resolve_right (not_infinite_iff_finite.mpr hfin))
      exact ⟨hY, hYX, hfrY, hdiff, hI, hQ, hF, fun c => isEmptyElim c, hBnd, hdp, hBR⟩
    | succ k ih =>
      intro Y NY hY hYX hfrY hdiff hI hQ hF hBnd hdp hJs hBR hle
      by_cases hsub : Subsingleton (ConnectedComponents (frontierSide s Y))
      · exact iterProg_i4R22_pad (k + 1) Y NY _ ⟨hY, hYX, hfrY, hdiff, hI, hQ, hF, fun _ _ _ => hsub.allEq _ _, hBnd, hdp, hBR⟩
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
          exact ⟨f (e0, 0), hbF' ⟨(e0, 0), ⟨hs', sphere_subset_closedBall hs', le_rfl⟩, rfl⟩, hflat e0 (sphere_subset_closedBall he0S)⟩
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
  refine ⟨b₁, r_final, L_int + L_half, hb₁, iterProg_stepW_bind
    (hStage1 L_int s0.card X N hX Subset.rfl hfrX rfl hInv hQ4 hdeep1 hJX hJXs rfl hH2_init (fun _ _ h => h) le_rfl) ?_⟩
  intro Y NY ⟨hY, hYX, hfrY, hdiff, hI, hQ, hF, hBnd, hdp, hJs, hfsEq, hBR⟩
  exact hStage15 L_half Y NY hY hYX hfrY hdiff hI hQ hF hBnd hdp hJs hBR (by rw [hfsEq])

end Poincare4D.H1.Handle.I4C