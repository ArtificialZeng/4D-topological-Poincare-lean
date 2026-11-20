import I4CAttachArc
import I4CSubExcision
import I4CClopenH1
import I4CReduction
import HNFCFinal

/-!
# Compiled obstruction to frozen `i4GeometryWR21` / `seqProg (stepW i4Allowed)` (`I4CObstruction`)

Proves unconditionally (zero open hypotheses, standard 3 axioms, using `handleNeatTargetR2_holds .subtract`
and `i4SubtractionExcision_holds`):
Whenever a neat tail `X` containing `{R.inputs.level b ≤ R.function}` has a clopen frontier subset
`C ⊆ frontier X ∩ interiorStratum U` with nonzero `clopenObstructionMap : H_2(X, ∂⁻_n X) →ₗ[ℤ] H_1(X)`:
1. No disjoint batch of subtracted 2-handles kills `H_2(X, ∂⁻_n X) → H_2(X, trace ∪ ∂⁻_n X)`.
2. No finite sequence `seqProg (stepW i4Allowed)` in `band R m b` reaches `InvUpTo 4 n`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private lemma attach_split_clopen {X C : Set (W U)} {N : NeatFrontier U X}
    (hC_clopen : IsClopen {x : frontier X | x.val ∈ C})
    (S : HandleSiteR2 X N .subtract) (hk : S.k = 2) :
    S.core '' attachArc S.placement S.k ⊆ C ∨
      Disjoint (S.core '' attachArc S.placement S.k) C := by
  have hconn : IsConnected (S.core '' attachArc S.placement S.k) :=
    (isConnected_attachArc_of_eq_two S.placement hk).image S.core S.smooth.continuous.continuousOn
  let subAtt : Set (frontier X) := {w : frontier X | w.val ∈ S.core '' attachArc S.placement S.k}
  have hpre : IsPreconnected subAtt := by
    rintro u v hu hv hsub ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hv
    have hcov : S.core '' attachArc S.placement S.k ⊆ U' ∪ V' := fun w hw =>
      hsub (show (⟨w, S.attaching hw⟩ : frontier X) ∈ subAtt from hw)
    obtain ⟨w, hw, hwU, hwV⟩ := hconn.isPreconnected U' V' hU' hV' hcov ⟨a.val, ha, hau⟩ ⟨b.val, hb, hbv⟩
    exact ⟨⟨w, S.attaching hw⟩, hw, hwU, hwV⟩
  by_cases hhit : (S.core '' attachArc S.placement S.k ∩ C).Nonempty
  · left
    obtain ⟨w₀, hw₀a, hw₀C⟩ := hhit
    intro w hw; by_contra hnc
    obtain ⟨z, -, hz1, hz2⟩ := hpre {x : frontier X | x.val ∈ C} {x : frontier X | x.val ∉ C}
      hC_clopen.isOpen hC_clopen.isClosed.isOpen_compl (fun z _ => em (z.val ∈ C))
      ⟨⟨w₀, S.attaching hw₀a⟩, hw₀a, hw₀C⟩ ⟨⟨w, S.attaching hw⟩, hw, hnc⟩
    exact hz2 hz1
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hhit)

private lemma disk_inter_frontier_eq {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .subtract) :
    S.disk ∩ frontier X = S.core '' attachArc S.placement S.k := by
  ext w; constructor
  · rintro ⟨⟨v, hv, rfl⟩, hfr⟩
    by_cases hva : v ∈ attachArc S.placement S.k
    · exact ⟨v, hva, rfl⟩
    · exact absurd (S.side ⟨v, ⟨hv, hva⟩, rfl⟩) hfr.2
  · rintro ⟨v, hv, rfl⟩
    have hvDom : v ∈ coreDom S.placement S.k := by
      cases hp : S.placement <;> simp only [attachArc, coreDom, hp] at hv ⊢
      · exact sphere_subset_closedBall hv
      · exact sphere_subset_closedBall hv
      · exact ⟨sphere_subset_closedBall hv.1, hv.2⟩
    exact ⟨⟨v, hvDom, rfl⟩, S.attaching ⟨v, hv, rfl⟩⟩

/-- One-step obstruction persistence under ANY subtracted 2-handle batch result `Res`. -/
theorem clopen_obstruction_step (R : OriginalRealization U) {n : ℕ}
    {X C : Set (W U)} {N : NeatFrontier U X}
    (hC_sub : C ⊆ frontier X) (hC_clopen : IsClopen {x : frontier X | x.val ∈ C})
    (hC_int : C ⊆ interiorStratum U)
    {j : ℕ} (S : Fin j → HandleSiteR2 X N .subtract) (hk : ∀ i, (S i).k = 2)
    (hdisj : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk))
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hfrY : IsCompact (frontier Res.tail))
    (hobs : ∃ x : integralRelativeHomology 2 (minusBoundary n X),
      clopenObstructionMap (clopen_in_minusBoundary R (neat_isClosed N) hC_sub hC_clopen hC_int) x ≠ 0) :
    integralRelativeHomologyMap 2 (ContinuousMap.id X)
        (subset_minusBoundary_traceMinus n Res.nested) ≠ 0 ∧
    ∃ C' : Set (W U), ∃ (hC'_sub : C' ⊆ frontier Res.tail)
      (hC'_clopen : IsClopen {x : frontier Res.tail | x.val ∈ C'})
      (hC'_int : C' ⊆ interiorStratum U),
      ∃ y : integralRelativeHomology 2 (minusBoundary n Res.tail),
        clopenObstructionMap (clopen_in_minusBoundary R Res.closed hC'_sub hC'_clopen hC'_int) y ≠ 0 := by
  let I₀ : Set (Fin j) := {i | (S i).core '' attachArc (S i).placement (S i).k ⊆ C}
  have hI₀_int : ∀ i ∈ I₀, (S i).disk ⊆ interiorStratum U := fun i hi => by
    have hp := placement_eq_interior_of_attach_in_interiorStratum (S i) (hk i) hC_int hi
    have hst := (S i).in_stratum
    dsimp only [HandleSiteR2.disk]
    rw [hp] at hst ⊢
    exact hst
  let A₀ : Set (W U) := C ∪ ⋃ i ∈ I₀, (S i).disk
  let A₁ : Set (W U) := (frontier X \ C) ∪ ⋃ i ∈ I₀ᶜ, (S i).disk
  have hA₀_int : A₀ ⊆ interiorStratum U := by
    rintro w (hw | hw)
    · exact hC_int hw
    · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hw; exact hI₀_int i hi hwi
  have hA₀_closed : IsClosed A₀ :=
    (isClosed_of_isClosed_in_closed isClosed_frontier hC_sub hC_clopen.isClosed).union
      (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => ((S i).hc_disk_isCompact).isClosed)
  have hA₁_closed : IsClosed A₁ :=
    (isClosed_of_isClosed_in_closed isClosed_frontier sdiff_subset (by
      convert hC_clopen.isOpen.isClosed_compl using 1; ext x; simp)).union
      (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => ((S i).hc_disk_isCompact).isClosed)
  have hA_disj : Disjoint A₀ A₁ := by
    rw [disjoint_left]; rintro w (hwC | hwD0) (⟨hwfr, hnc⟩ | hwD1)
    · exact hnc hwC
    · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hwD1
      have hwa : w ∈ (S i).core '' attachArc (S i).placement (S i).k := by
        rw [← disk_inter_frontier_eq]; exact ⟨hwi, hC_sub hwC⟩
      rcases attach_split_clopen hC_clopen (S i) (hk i) with hi0 | hdisjC
      · exact hi hi0
      · exact hdisjC.le_bot ⟨hwa, hwC⟩
    · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hwD0
      exact hnc (hi ((disk_inter_frontier_eq (S i)).subset ⟨hwi, hwfr⟩))
    · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hwD0
      obtain ⟨i', hi', hwi'⟩ := mem_iUnion₂.mp hwD1
      exact (hdisj (fun h : i = i' => hi' (h ▸ hi))).le_bot ⟨hwi, hwi'⟩
  have hA_cov : frontier X ∪ ⋃ i, (S i).disk ⊆ A₀ ∪ A₁ := by
    rintro w (hw | hw)
    · by_cases hwC : w ∈ C
      · exact Or.inl (Or.inl hwC)
      · exact Or.inr (Or.inl ⟨hw, hwC⟩)
    · obtain ⟨i, hwi⟩ := mem_iUnion.mp hw
      by_cases hi : i ∈ I₀
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hwi⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hwi⟩))
  let T : Set (W U) := trace .subtract X Res.tail
  have hT_closed : IsClosed T := (neat_isClosed N).inter isOpen_interior.isClosed_compl
  obtain ⟨-, H, -, -, hone, hfix, hbot, htop⟩ := Res.retract_core
  let r : C(T, W U) := ⟨fun z => H (1, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let T₀ : Set (W U) := {w | ∃ hw : w ∈ T, r ⟨w, hw⟩ ∈ A₀}
  let T₁ : Set (W U) := {w | ∃ hw : w ∈ T, r ⟨w, hw⟩ ∈ A₁}
  have hT₀_closed : IsClosed T₀ :=
    isClosed_of_isClosed_in_closed hT_closed (fun _ ⟨hw, _⟩ => hw) (by
      convert hA₀_closed.preimage r.continuous using 1
      ext ⟨w, hw⟩; simp [T₀, hw])
  have hT₁_closed : IsClosed T₁ :=
    isClosed_of_isClosed_in_closed hT_closed (fun _ ⟨hw, _⟩ => hw) (by
      convert hA₁_closed.preimage r.continuous using 1
      ext ⟨w, hw⟩; simp [T₁, hw])
  have hT_cov : T ⊆ T₀ ∪ T₁ := fun w hw =>
    (hA_cov (hone ⟨w, hw⟩)).imp (fun h0 => ⟨hw, h0⟩) (fun h1 => ⟨hw, h1⟩)
  have hT_disj : Disjoint T₀ T₁ :=
    disjoint_left.mpr fun _ ⟨_, h0⟩ ⟨_, h1⟩ => hA_disj.le_bot ⟨h0, h1⟩
  have hT₀_int : T₀ ⊆ interiorStratum U := by
    rintro w ⟨hw, h0⟩ (hwb | hwt)
    · exact (sideSet_disjoint_interiorStratum .bottom).le_bot ⟨hbot 1 ⟨w, hw⟩ hwb, hA₀_int h0⟩
    · exact (sideSet_disjoint_interiorStratum .top).le_bot ⟨htop 1 ⟨w, hw⟩ hwt, hA₀_int h0⟩
  have hT₀_inter_frX : ∀ w ∈ frontier X, (w ∈ T₀ ↔ w ∈ C) := by
    intro w hw
    have hwT : w ∈ T := ⟨(neat_isClosed N).frontier_subset hw, fun hi => hw.2 (interior_mono Res.nested hi)⟩
    have hfixw : r ⟨w, hwT⟩ = w := hfix 1 ⟨w, hwT⟩ (Or.inl hw)
    constructor
    · rintro ⟨_, h0⟩; rw [hfixw] at h0
      rcases h0 with hwC | hwD
      · exact hwC
      · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hwD; exact hi ((disk_inter_frontier_eq (S i)).subset ⟨hwi, hw⟩)
    · intro hwC; exact ⟨hwT, by rw [hfixw]; exact Or.inl hwC⟩
  let D_trace : Set (traceMinus n X Res.tail) := {z : traceMinus n X Res.tail | z.val.val ∈ T₀}
  have hD_trace_clopen : IsClopen D_trace := by
    have h1 : IsClosed D_trace := hT₀_closed.preimage (continuous_subtype_val.comp continuous_subtype_val)
    have h2 : IsClosed D_traceᶜ := by
      have heq : D_traceᶜ = {z : traceMinus n X Res.tail | z.val.val ∈ T₁ ∪ (X ∩ sideSet U (minusSide n))} := by
        ext z; constructor
        · intro hz
          rcases z.property with hT | hS
          · exact (hT_cov hT).elim (fun h0 => absurd h0 hz) Or.inl
          · exact Or.inr hS
        · rintro (h1' | ⟨-, hs⟩) h0
          · exact hT_disj.le_bot ⟨h0, h1'⟩
          · exact (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hs, hT₀_int h0⟩
      rw [heq]
      exact (hT₁_closed.union ((neat_isClosed N).inter (sideSet_isClosed R (minusSide n)))).preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    exact ⟨h1, isClosed_compl_iff.mp h2⟩
  let C' : Set (W U) := frontier Res.tail ∩ T₀
  have hC'_sub : C' ⊆ frontier Res.tail := inter_subset_left
  have hC'_int : C' ⊆ interiorStratum U := inter_subset_right.trans hT₀_int
  have hC'_clopen : IsClopen {y : frontier Res.tail | y.val ∈ C'} := by
    have h1 : IsClosed {y : frontier Res.tail | y.val ∈ C'} :=
      (isClosed_frontier.inter hT₀_closed).preimage continuous_subtype_val
    have h2 : IsClosed ({y : frontier Res.tail | y.val ∈ C'}ᶜ) := by
      have heq : ({y : frontier Res.tail | y.val ∈ C'}ᶜ) = {y : frontier Res.tail | y.val ∈ T₁} := by
        ext y
        have hyT : y.val ∈ T := ⟨Res.nested (Res.closed.frontier_subset y.property), y.property.2⟩
        exact ⟨fun hnc => (hT_cov hyT).elim (fun h0 => absurd ⟨y.property, h0⟩ hnc) id,
          fun h1' ⟨_, h0⟩ => hT_disj.le_bot ⟨h0, h1'⟩⟩
      rw [heq]; exact hT₁_closed.preimage continuous_subtype_val
    exact ⟨h1, isClosed_compl_iff.mp h2⟩
  have hCD1 : ∀ a : minusBoundary n X, a ∈ {x : minusBoundary n X | x.val.val ∈ C} ↔
      singularPairRestriction (ContinuousMap.id X) (subset_minusBoundary_traceMinus n Res.nested) a ∈ D_trace := by
    intro a; change a.val.val ∈ C ↔ a.val.val ∈ T₀
    rcases a.property with hf | ⟨-, hs⟩
    · exact (hT₀_inter_frX a.val.val hf).symm
    · exact ⟨fun h => absurd (hC_int h) (fun hi => (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hs, hi⟩),
        fun h => absurd (hT₀_int h) (fun hi => (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hs, hi⟩)⟩
  have hnat1 := clopenObstructionMap_natural (ContinuousMap.id X) (subset_minusBoundary_traceMinus n Res.nested)
    (clopen_in_minusBoundary R (neat_isClosed N) hC_sub hC_clopen hC_int) hD_trace_clopen hCD1
  rw [integralSingularHomologyMap_id, LinearMap.id_comp] at hnat1
  obtain ⟨x, hx⟩ := hobs
  have hιx_ne : integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (subset_minusBoundary_traceMinus n Res.nested) x ≠ 0 := by
    intro h0; have hval := LinearMap.congr_fun hnat1 x
    rw [LinearMap.comp_apply, h0, map_zero] at hval; exact hx hval
  have hCD2 : ∀ b : minusBoundary n Res.tail, b ∈ {y : minusBoundary n Res.tail | y.val.val ∈ C'} ↔
      singularPairRestriction (inclSub Res.nested) (mapsTo_minusBoundary_traceMinus n Res.nested) b ∈ D_trace := by
    intro b; change b.val.val ∈ C' ↔ b.val.val ∈ T₀
    rcases b.property with hf | ⟨-, hs⟩
    · exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩
    · exact ⟨fun h => absurd (hC'_int h) (fun hi => (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hs, hi⟩),
        fun h => absurd (hT₀_int h) (fun hi => (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hs, hi⟩)⟩
  have hnat2 := clopenObstructionMap_natural (inclSub Res.nested) (mapsTo_minusBoundary_traceMinus n Res.nested)
    (clopen_in_minusBoundary R Res.closed hC'_sub hC'_clopen hC'_int) hD_trace_clopen hCD2
  obtain ⟨y, hy⟩ := (i4SubtractionExcision_holds n 2 X Res.tail N Res.neat Res.nested hfrY).2
    (integralRelativeHomologyMap 2 (ContinuousMap.id X) (subset_minusBoundary_traceMinus n Res.nested) x)
  have hy_obs : clopenObstructionMap (clopen_in_minusBoundary R Res.closed hC'_sub hC'_clopen hC'_int) y ≠ 0 := by
    intro h0; have hval2 := LinearMap.congr_fun hnat2 y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h0, map_zero, hy] at hval2
    have hval1 := LinearMap.congr_fun hnat1 x; rw [LinearMap.comp_apply] at hval1
    exact hx (hval1.trans hval2.symm)
  exact ⟨fun h0 => hιx_ne (by rw [h0]; rfl), C', hC'_sub, hC'_clopen, hC'_int, y, hy_obs⟩

/-- COMPILED OBSTRUCTION (induction on `L`): no `L`-step sequence of subtracted 2-handle
batches in `band R m b` can kill the clopen interior-frontier obstruction. -/
theorem not_iterProg_i4Allowed_of_clopen_obstruction (R : OriginalRealization U)
    {m n b : ℕ} (hn : 0 < n) :
    ∀ (L : ℕ) (X : Set (W U)) (N : NeatFrontier U X),
      {x | R.inputs.level b ≤ R.function x} ⊆ X →
      ∀ (C : Set (W U)) (hC_sub : C ⊆ frontier X)
        (hC_clopen : IsClopen {x : frontier X | x.val ∈ C})
        (hC_int : C ⊆ interiorStratum U),
        (∃ x : integralRelativeHomology 2 (minusBoundary n X),
          clopenObstructionMap (clopen_in_minusBoundary R (neat_isClosed N) hC_sub hC_clopen hC_int) x ≠ 0) →
      ¬ iterProg (stepW i4Allowed) L (band R m b) X N (fun Y _ => InvUpTo 4 n Y)
  | 0, X, N, _, C, hC_sub, hC_clopen, hC_int, ⟨x, hx⟩, hInv4 => by
    have hsub := (inv4_iff_minusBoundary n X).mp (hInv4.2.2.2.1 (by omega))
    exact hx (by rw [hsub.allEq x 0, map_zero])
  | L + 1, X, N, hdeep, C, hC_sub, hC_clopen, hC_int, hobs, hstep => by
    obtain ⟨mode, j, S, hall, hdisj, O, hO, hSO, hOB, hallRes⟩ := hstep
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact not_iterProg_i4Allowed_of_clopen_obstruction R hn L X N hdeep
        C hC_sub hC_clopen hC_int hobs (hallRes (emptyHandleResultR2 N mode S O))
    · have hmode : mode = .subtract := (hall ⟨0, hj⟩).1
      subst hmode
      have hk : ∀ i, (S i).k = 2 := fun i => (hall i).2
      obtain ⟨Res⟩ := handleNeatTargetR2_holds .subtract X N j S hdisj O hO hSO
      have hout : Res.tail \ band R m b = X \ band R m b := diff_eq_of_diff_eq Res.outside hOB
      have hfrY : IsCompact (frontier Res.tail) := isCompact_frontier_of_outside_band R le_rfl hdeep hout
      have hdeepY : {x | R.inputs.level b ≤ R.function x} ⊆ Res.tail := fun w hw => by
        have hwX : w ∈ X \ band R m b := ⟨hdeep hw, fun hband => not_lt_of_ge hw hband.2⟩
        rw [← hout] at hwX; exact hwX.1
      obtain ⟨-, C', hC'_sub, hC'_clopen, hC'_int, y, hy⟩ :=
        clopen_obstruction_step R hC_sub hC_clopen hC_int S hk hdisj Res hfrY hobs
      exact not_iterProg_i4Allowed_of_clopen_obstruction R hn L Res.tail Res.neat hdeepY
        C' hC'_sub hC'_clopen hC'_int ⟨y, hy⟩ (hallRes Res)

/-- COMPILED OBSTRUCTION TO `i4GeometryWR21`: no finite `seqProg (stepW i4Allowed)` in
`band R m b` can satisfy `InvUpTo 4 n` from any neat tail carrying a clopen interior-frontier obstruction. -/
theorem not_seqProg_i4Allowed_of_clopen_obstruction (R : OriginalRealization U)
    {m n b : ℕ} (hn : 0 < n) {X : Set (W U)} (N : NeatFrontier U X)
    (hdeep : {x | R.inputs.level b ≤ R.function x} ⊆ X)
    {C : Set (W U)} (hC_sub : C ⊆ frontier X)
    (hC_clopen : IsClopen {x : frontier X | x.val ∈ C})
    (hC_int : C ⊆ interiorStratum U)
    (hobs : ∃ x : integralRelativeHomology 2 (minusBoundary n X),
      clopenObstructionMap (clopen_in_minusBoundary R (neat_isClosed N) hC_sub hC_clopen hC_int) x ≠ 0) :
    ¬ seqProg (stepW i4Allowed) (band R m b) X N (fun Y _ => InvUpTo 4 n Y) := by
  rintro ⟨L, hL⟩
  exact not_iterProg_i4Allowed_of_clopen_obstruction R hn L X N hdeep
    C hC_sub hC_clopen hC_int hobs hL

end Poincare4D.H1.Handle.I4C
