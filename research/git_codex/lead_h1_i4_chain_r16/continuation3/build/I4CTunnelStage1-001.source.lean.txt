import I4CTunnelBand
import H1I2R3Connected
import I4CReduction

/-!
# T2 PROVED UNCONDITIONALLY: Stage 1 tunneling of isolated interior frontier components (`I4CTunnelStage1`)

Proves with ZERO open hypotheses (`i4TunnelSeq_holds`):
For every `m n : ℕ` (`0 < n`), closed neat tail `X` with `InvUpTo 3 n X`,
`ComponentsMeetFrontier U (minusSide n) X`, `X ⊆ {level m < f}`, `{level h ≤ f} ⊆ X`,
there exists `b₁ ≥ h` and a finite sequence `seqProg (stepW i4AllowedR22) (band R m b₁) X N`
of single (`j = 1`) interior `k = 1` subtracted handles ending at a neat tail `(Y, NY)` satisfying:
- `IsClosed Y`, `InvUpTo 3 n Y`, `ComponentsMeetFrontier U (minusSide n) Y`,
- `FrontierComponentsMeetSide U (minusSide n) Y`, and `{level b₁ ≤ f} ⊆ Y`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Pad `iterProg (stepW i4AllowedR22)` by empty (`j = 0, O = ∅`) steps, which preserve `Res.tail = Y`. -/
theorem iterProg_i4R22_pad {B : Set (W U)} : ∀ (k : ℕ) (Y : Set (W U)) (NY : NeatFrontier U Y)
    (Q : Set (W U) → Prop), Q Y → iterProg (stepW i4AllowedR22) k B Y NY (fun Z _ => Q Z) := by
  intro k
  induction k with
  | zero => intro Y NY Q hQ; exact hQ
  | succ k ih =>
    intro Y NY Q hQ
    refine ⟨.subtract, 0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      ∅, isOpen_empty, fun i => Fin.elim0 i, empty_subset _, fun Res => ?_⟩
    have hEq : Res.tail = Y := by have := Res.outside; simp only [sdiff_empty] at this; exact this
    exact ih Res.tail Res.neat Q (by rw [hEq]; exact hQ)

/-- T2 COMPLETE UNCONDITIONALLY: Stage 1 tunneling via `seqProg (stepW i4AllowedR22)` with ZERO
open hypotheses! Eliminates all isolated interior frontier components while keeping `InvUpTo 3`,
`ComponentsMeetFrontier`, `Y ⊆ X`, and `{level b₁ ≤ f} ⊆ Y`. -/
theorem i4TunnelSeq_holds (R : OriginalRealization U) :
    ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
      InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
      X ⊆ {x | R.inputs.level m < R.function x} →
      ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
        ∃ b₁, h ≤ b₁ ∧ seqProg (stepW i4AllowedR22) (band R m b₁) X N
          (fun Y _ => IsClosed Y ∧ Y ⊆ X ∧ InvUpTo 3 n Y ∧ ComponentsMeetFrontier U (minusSide n) Y ∧
            FrontierComponentsMeetSide U (minusSide n) Y ∧ {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y) := by
  classical
  intro m n hn X N hX hInv hQ4 habove h hdeep
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun k => (R.inputs.lower k).trans (R.inputs.upper k))
  have hKX : IsCompact (frontier X) :=
    (isCompact_compactCompl_of_deep R hdeep).of_isClosed_subset isClosed_frontier
      (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
  have hb1 : ∃ b₁, h ≤ b₁ ∧ frontier X ⊆ band R m b₁ ∧
      ∀ a b : frontier X, JoinedIn (X ∩ band R m b₁) a.val b.val := by
    by_cases hne : (frontier X).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have : Finite (ConnectedComponents (frontier X)) := frontier_finite_components N hKX
      let : Fintype (ConnectedComponents (frontier X)) := Fintype.ofFinite _
      let rep (c : ConnectedComponents (frontier X)) : frontier X :=
        (cc_exists_mk c).choose
      have hrep (c : ConnectedComponents (frontier X)) : ConnectedComponents.mk (rep c) = c :=
        (cc_exists_mk c).choose_spec
      have hjoin_all : ∀ x y : X, Joined x y := H1I2.neat_all_joined R N (hInv.1 (by decide)) h hdeep
      have hpath (c : ConnectedComponents (frontier X)) :
          ∃ γ : Path x0 (rep c).val, range γ ⊆ X := by
        obtain ⟨γ⟩ := hjoin_all ⟨x0, hX.frontier_subset hx0⟩ ⟨(rep c).val, hX.frontier_subset (rep c).property⟩
        exact ⟨γ.map continuous_subtype_val, by rintro _ ⟨t, rfl⟩; exact (γ t).property⟩
      choose γ hγX using hpath
      let K_all : Set (W U) := frontier X ∪ ⋃ c, range (γ c)
      have hK_all : IsCompact K_all :=
        hKX.union (isCompact_iUnion fun c => isCompact_range (γ c).continuous)
      obtain ⟨b₁, hb₁, hlt⟩ := exists_level_gt_on_compact R hK_all h
      have hK_band : K_all ⊆ band R m b₁ := fun w hw => by
        refine ⟨habove ?_, hlt w hw⟩
        rcases hw with hf | hu
        · exact hX.frontier_subset hf
        · obtain ⟨c, hc⟩ := mem_iUnion.mp hu; exact hγX c hc
      have hfrB : frontier X ⊆ band R m b₁ := subset_union_left.trans hK_band
      let : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected N
      have hto_rep (a : frontier X) : JoinedIn (X ∩ band R m b₁) a.val (rep (ConnectedComponents.mk a)).val := by
        have hcc : connectedComponent a = connectedComponent (rep (ConnectedComponents.mk a)) :=
          ConnectedComponents.coe_eq_coe.mp (hrep _).symm
        obtain ⟨p⟩ := (connectedComponent_eq_iff_joined a _).mp hcc
        exact ⟨p.map continuous_subtype_val, fun t => ⟨hX.frontier_subset (p t).property, hfrB (p t).property⟩⟩
      refine ⟨b₁, hb₁, hfrB, fun a b => ?_⟩
      have hxa : JoinedIn (X ∩ band R m b₁) x0 (rep (ConnectedComponents.mk a)).val :=
        ⟨γ _, fun t => ⟨hγX _ (mem_range_self t), hK_band (Or.inr (mem_iUnion.mpr ⟨_, mem_range_self t⟩))⟩⟩
      have hxb : JoinedIn (X ∩ band R m b₁) x0 (rep (ConnectedComponents.mk b)).val :=
        ⟨γ _, fun t => ⟨hγX _ (mem_range_self t), hK_band (Or.inr (mem_iUnion.mpr ⟨_, mem_range_self t⟩))⟩⟩
      exact (hto_rep a).trans (hxa.symm.trans (hxb.trans (hto_rep b).symm))
    · refine ⟨h, le_rfl, fun w hw => False.elim (hne ⟨w, hw⟩), fun a => False.elim (hne ⟨a.val, a.property⟩)⟩
  obtain ⟨b₁, hb₁, hfrX, hJX⟩ := hb1
  have hdeep1 : {x | R.inputs.level b₁ ≤ R.function x} ⊆ X := fun x hx =>
    hdeep (le_trans (hmono.monotone hb₁) hx)
  have hind : ∀ k : ℕ, ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y → Y ⊆ X →
      InvUpTo 3 n Y → ComponentsMeetFrontier U (minusSide n) Y →
      {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y →
      frontier Y ⊆ band R m b₁ → (∀ a b : frontier Y, JoinedIn (Y ∩ band R m b₁) a.val b.val) →
      isoCount (minusSide n) Y ≤ k →
      iterProg (stepW i4AllowedR22) k (band R m b₁) Y NY
        (fun Z _ => IsClosed Z ∧ Z ⊆ X ∧ InvUpTo 3 n Z ∧ ComponentsMeetFrontier U (minusSide n) Z ∧
          FrontierComponentsMeetSide U (minusSide n) Z ∧ {x | R.inputs.level b₁ ≤ R.function x} ⊆ Z) := by
    intro k
    induction k with
    | zero =>
      intro Y NY hY hYX hI hQ hdp _ _ hle
      have hKY : IsCompact (frontier Y) :=
        (isCompact_compactCompl_of_deep R hdp).of_isClosed_subset isClosed_frontier
          (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
      exact ⟨hY, hYX, hI, hQ, (isoCount_eq_zero_iff NY hKY).mp (Nat.eq_zero_of_le_zero hle), hdp⟩
    | succ k ih =>
      intro Y NY hY hYX hI hQ hdp hfrY hJY hle
      have hKY : IsCompact (frontier Y) :=
        (isCompact_compactCompl_of_deep R hdp).of_isClosed_subset isClosed_frontier
          (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
      by_cases hF : FrontierComponentsMeetSide U (minusSide n) Y
      · exact iterProg_i4R22_pad (k + 1) Y NY _ ⟨hY, hYX, hI, hQ, hF, hdp⟩
      · have hne_iso : (isolatedFrontierComps (minusSide n) Y).Nonempty := by
          rw [nonempty_iff_ne_empty]; intro he; exact hF ((isolatedFrontierComps_eq_empty_iff hY).mp he)
        obtain ⟨c0, hc0⟩ := hne_iso
        obtain ⟨a, ha_eq⟩ := cc_exists_mk c0
        have ha_iso : ConnectedComponents.mk a ∈ isolatedFrontierComps (minusSide n) Y := ha_eq.symm ▸ hc0
        have hq_side : ∃ q' : Y, q'.val ∈ sideSet U (minusSide n) := by
          cases hside : minusSide n
          · obtain ⟨q1, -⟩ := (hI.2.1 (by decide)).1.1 ⟨a.val, hY.frontier_subset a.property⟩; exact ⟨q1.val, q1.property⟩
          · obtain ⟨q1, -⟩ := (hI.2.1 (by decide)).2.1 ⟨a.val, hY.frontier_subset a.property⟩; exact ⟨q1.val, q1.property⟩
        obtain ⟨q', hq's⟩ := hq_side
        obtain ⟨bval, hbc, hbfr⟩ := hQ q'.val ⟨q'.property, hq's⟩
        let b : frontier Y := ⟨bval, hbfr⟩
        have hdiff : ConnectedComponents.mk a ≠ ConnectedComponents.mk b := fun heq =>
          ha_iso b heq.symm (connectedComponentIn_subset _ _ hbc).2
        obtain ⟨A, hpA, hAsupp, ha'F, hb'F, hca, hcb⟩ :=
          exists_interior_arcRequest_of_joined NY (isOpen_band R m b₁) (hfrY a.property) (hfrY b.property) hdiff (hJY a b)
        obtain ⟨S0, hk1, hpl, hdisk, hjoin_ends⟩ := singleInteriorOneSite_of_arcRequest NY A hpA
        let S : Fin 1 → HandleSiteR2 Y NY .subtract := fun _ => S0
        have hBint_open : IsOpen (band R m b₁ ∩ interiorStratum U) :=
          (isOpen_band R m b₁).inter ((isClosed_sideSet_uncond .bottom).union (isClosed_sideSet_uncond .top)).isOpen_compl
        have hcomp_disk : IsCompact S0.disk := by
          have hdom : coreDom S0.placement S0.k = closedBall (0 : Disk S0.k) 1 := by rw [hpl]; rfl
          change IsCompact (S0.core '' coreDom S0.placement S0.k); rw [hdom]
          exact (isCompact_closedBall 0 1).image S0.smooth.continuous
        have : LocallyCompactSpace (W U) := ActualImprovedCompactEndComponents.actual_locallyCompactSpace
        obtain ⟨O, hO_open, hdisk_O, hO_cl, -⟩ :=
          exists_open_between_and_isCompact_closure hcomp_disk hBint_open (hdisk.trans hAsupp)
        refine ⟨.subtract, 1, S, fun _ => ⟨rfl, Or.inl hk1⟩,
          fun i j hij => False.elim (hij (Subsingleton.elim i j)),
          O, hO_open, fun _ => hdisk_O, (subset_closure.trans hO_cl).trans inter_subset_left, fun Res => ?_⟩
        have hOB : O ⊆ band R m b₁ := (subset_closure.trans hO_cl).trans inter_subset_left
        have hOint : O ⊆ interiorStratum U := (subset_closure.trans hO_cl).trans inter_subset_right
        have hdp_new : {x | R.inputs.level b₁ ≤ R.function x} ⊆ Res.tail := fun x hx => by
          have hxO : x ∈ Y \ O := ⟨hdp hx, fun ho => not_lt_of_ge hx (hOB ho).2⟩
          rw [← Res.outside] at hxO; exact hxO.1
        have hKZ : IsCompact (frontier Res.tail) :=
          (isCompact_compactCompl_of_deep R hdp_new).of_isClosed_subset isClosed_frontier
            (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)
        have hInv_new := invUpTo_three_of_single_interior_subtract R hY hpl hOB Res hI
        have hQ_new := single_interior_componentsMeetFrontier hOint Res hQ
        obtain ⟨hfr_new, hJ_new⟩ := band_frontier_joined_of_single_interior NY (isOpen_band R m b₁)
          hfrY hJY hpl (hO_cl.trans inter_subset_left) Res
        have hlt_iso : isoCount (minusSide n) Res.tail < isoCount (minusSide n) Y :=
          isoCount_lt_of_single_interior_connect NY hKY hpl Res hKZ
            (hca.symm ▸ hcb.symm ▸ hdiff) (hca.symm ▸ ha_iso) hjoin_ends
        exact ih Res.tail Res.neat Res.closed (Res.nested.trans hYX) hInv_new hQ_new hdp_new hfr_new hJ_new (by omega)
  exact ⟨b₁, hb₁, isoCount (minusSide n) X, hind (isoCount (minusSide n) X) X N hX Subset.rfl hInv hQ4 hdeep1 hfrX hJX le_rfl⟩

end Poincare4D.H1.Handle.I4C
