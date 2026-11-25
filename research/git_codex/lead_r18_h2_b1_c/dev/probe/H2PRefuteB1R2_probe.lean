import H2PPocketHomology

/-! Compiled refutation of `yplus_pi1Data_on_jointR2`, `qplus_pi1Data_on_jointR2`,
and `b1_on_jointR2` on `jointLayoutR2 O B X` at index `0`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology

section RefuteB1
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def pocketSide (n : ℕ) : H1.Handle.Side :=
  if n % 2 = 1 then .bottom else .top

private theorem interior_sdiff_pocket {R : OriginalRealization U} {A : Set (W U)}
    {s : H1.Handle.Side} {lo hi : ℕ} (K : PocketInTail R A s lo hi) :
    interior (A \ K.openPocket) = interior A \ K.closedPocket := by
  ext x; constructor
  · intro hx
    refine ⟨interior_mono sdiff_subset hx, fun hcp => ?_⟩
    have hhm : x ∈ K.hemiPocket := K.hemi_eq_diff ▸ ⟨hcp, (interior_subset hx).2⟩
    exact (show x ∈ frontier (A \ K.openPocket) from K.frontier_eq.symm ▸ Or.inr hhm).2 hx
  · intro ⟨hInt, hncp⟩
    exact interior_maximal (s := interior A ∩ K.closedPocketᶜ)
      (fun y hy => ⟨interior_subset hy.1, fun hop => hy.2 (K.open_sub_closed hop)⟩)
      (isOpen_interior.inter K.closed_isCompact.isClosed.isOpen_compl) ⟨hInt, hncp⟩

private theorem prov_step_lt {R : OriginalRealization U} {T : ℕ → Set (W U)}
    (B : H1.BandProvenance R T) (k : ℕ) : B.lo k < B.lo (k + 1) ∧ B.hi k < B.hi (k + 1) :=
  ⟨(B.lo_lt k).trans ((B.lt_hi k).trans (B.hi_lt k)),
   (B.hi_lt k).trans ((B.lo_lt (k + 1)).trans (B.lt_hi (k + 1)))⟩

private theorem resident_in_widened_band (O0 : AnchoredOutput seed) {n : ℕ} (hn : 0 < n) :
    let R := H1.Handle.H1F.anchoredOriginalRealization seed
    (interior (O0.ends.raw.tail (3 * n)) ∩
      H1.band R (O0.provenance.lo (3 * n)) (O0.provenance.hi (3 * n + 2)) ∩
      sideSet U (pocketSide n)).Nonempty := by
  let R := H1.Handle.H1F.anchoredOriginalRealization seed
  have hpos1 : 0 < 3 * n + 1 := by omega
  obtain ⟨z₀, hz₀_fr, hz₀_side⟩ := positive_frontier_meets_side O0 (pocketSide n) hpos1
  have hz₀_mem : z₀ ∈ O0.ends.raw.tail (3 * n + 1) := (O0.ends.raw.closed _).frontier_subset hz₀_fr
  have hz₀_int : z₀ ∈ interior (O0.ends.raw.tail (3 * n)) := O0.ends.raw.nested (3 * n) hz₀_mem
  have habove : R.inputs.level (O0.provenance.lo (3 * n)) < R.function z₀ :=
    (H1.level_strictMono R (prov_step_lt O0.provenance (3 * n)).1).trans (O0.provenance.above hpos1 hz₀_mem)
  have hz₀_cl : z₀ ∈ closure (O0.ends.raw.tail (3 * n + 1))ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hz₀_fr; exact hz₀_fr.2
  have hbelow : R.function z₀ < R.inputs.level (O0.provenance.hi (3 * n + 2)) :=
    ((H1.mem_exhaustion R _ z₀).1 (O0.provenance.closure_compl_subset hpos1 hz₀_cl)).trans_lt
      (H1.level_strictMono R (prov_step_lt O0.provenance (3 * n + 1)).2)
  exact ⟨z₀, ⟨hz₀_int, habove, hbelow⟩, hz₀_side⟩

private theorem not_pi1Data_pushed_pocket (O : AnchoredOutput seed) {Z : RelTriad U}
    {S CP : Set (W U)} (hS_whole : S ⊆ whole O 0) (hCP_sub : CP ⊆ S)
    (hCP_closed : IsClosed CP) (hrest_closed : IsClosed (S \ CP)) (hCP_ne : CP.Nonempty)
    (hcar : Z.carrier = (rawMotionAt O 0).finish '' smoothImage O 0 hS_whole)
    (hlow : Disjoint ((fun z : whole O 0 => (rawMotionAt O 0).finish (smoothTrack O 0 (1, z))) ''
      {z : whole O 0 | z.val ∈ CP}) Z.lower) : ¬ Pi1Data Z := by
  intro hpi
  let w := canonicalWindows O
  let trk : whole O 0 → W U := fun z => smoothTrack O 0 (1, z)
  let push1 : whole O 0 → W U := fun z => (rawMotionAt O 0).finish (trk z)
  have hpush1_cont : Continuous push1 := (finish_continuous (rawMotionAt O 0)).comp
    ((smoothTrack O 0).continuous.comp (continuous_const.prodMk continuous_id))
  have hpush1_inj : Injective push1 := ((rawMotionAt O 0).injective 1).comp (smoothTrack_embedding O 0 1).injective
  let : CompactSpace (whole O 0) := isCompact_iff_compactSpace.mp (tail_shell_compact O (w.first 0) (w.finish 0))
  let S1 : Set (whole O 0) := {z | z.val ∈ CP}
  let S2 : Set (whole O 0) := {z | z.val ∈ S \ CP}
  let C := push1 '' S1; let R_set := push1 '' S2
  have hC_comp : IsCompact C :=
    (isCompact_univ.of_isClosed_subset (hCP_closed.preimage continuous_subtype_val) (subset_univ _)).image hpush1_cont
  have hR_comp : IsCompact R_set :=
    (isCompact_univ.of_isClosed_subset (hrest_closed.preimage continuous_subtype_val) (subset_univ _)).image hpush1_cont
  have hcov : Z.carrier = C ∪ R_set := by
    rw [hcar]; ext u; constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      by_cases hc : z.val ∈ CP
      · exact Or.inl ⟨⟨z.val, hS_whole z.property⟩, hc, rfl⟩
      · exact Or.inr ⟨⟨z.val, hS_whole z.property⟩, ⟨z.property, hc⟩, rfl⟩
    · rintro (⟨z, hz1, rfl⟩ | ⟨z, hz2, rfl⟩)
      · exact ⟨trk z, ⟨⟨z.val, hCP_sub hz1⟩, rfl⟩, rfl⟩
      · exact ⟨trk z, ⟨⟨z.val, hz2.1⟩, rfl⟩, rfl⟩
  have hd_CR : Disjoint C R_set := disjoint_left.2 fun _ ⟨z₁, hz₁, heq₁⟩ ⟨z₂, hz₂, heq₂⟩ =>
    hz₂.2 (hpush1_inj (heq₁.trans heq₂.symm) ▸ hz₁)
  obtain ⟨x₀, hx₀⟩ := hCP_ne
  let z₀ : whole O 0 := ⟨x₀, hS_whole (hCP_sub hx₀)⟩
  have hx₀C : push1 z₀ ∈ C := ⟨z₀, hx₀, rfl⟩
  have hCZ : C ⊆ Z.carrier := fun x hx => by rw [hcov]; exact Or.inl hx
  obtain ⟨a, haJ⟩ := hpi.lower_meets ⟨push1 z₀, hCZ hx₀C⟩
  have hCl : IsClopen {z : Z.carrier | z.val ∈ C} :=
    ⟨hC_comp.isClosed.preimage continuous_subtype_val, by
      rw [show {z : Z.carrier | z.val ∈ C} = {z | z.val ∉ R_set} from Set.ext fun z =>
        ⟨fun hc hr => disjoint_left.1 hd_CR hc hr,
         fun hnr => (show z.val ∈ C ∪ R_set by rw [← hcov]; exact z.property).resolve_right hnr⟩]
      exact hR_comp.isClosed.isOpen_compl.preimage continuous_subtype_val⟩
  obtain ⟨ha_in_C, _⟩ := clopenSub_joined hCZ hCl ⟨push1 z₀, hx₀C⟩ (inc Z.lower Z.carrier Z.lower_in a) haJ
  exact disjoint_left.1 hlow ha_in_C a.property

/-- From any `O0 : AnchoredOutput seed`, carving smooth boundary half-5-ball pockets on
alternating physical ends produces a valid `O : AnchoredOutput seed` on which BOTH
`Pi1Data ((jointLayoutR2 O B X).Yplus 0)` and `Pi1Data ((jointLayoutR2 O B X).Qplus 0)`
fail simultaneously (and hence `B1TargetR2` fails) for all `B, X`. -/
theorem refute_b1_and_pi1Data_on_jointR2 (O0 : AnchoredOutput seed) :
    ∃ O : AnchoredOutput seed, ∀ (B X : ℕ → RelTriad U),
      ¬ Pi1Data ((jointLayoutR2 O B X).Yplus 0) ∧
      ¬ Pi1Data ((jointLayoutR2 O B X).Qplus 0) ∧
      ¬ (∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I) := by
  classical
  let R := H1.Handle.H1F.anchoredOriginalRealization seed
  let lo1 (n : ℕ) : ℕ := O0.provenance.lo (3 * n)
  let src1 (n : ℕ) : ℕ := O0.provenance.src (3 * n)
  let hi1 (n : ℕ) : ℕ := O0.provenance.hi (3 * n + 2)
  let K (m : ℕ) : PocketInTail R (O0.ends.raw.tail (3 * (m + 1))) (pocketSide (m + 1)) (lo1 (m + 1)) (hi1 (m + 1)) :=
    Classical.choice (exists_pocketInTail R (O0.neat (3 * (m + 1)) (by omega)) (pocketSide (m + 1))
      (resident_in_widened_band O0 (Nat.succ_pos m)))
  let newTail (n : ℕ) : Set (W U) :=
    Nat.casesOn n univ (fun m => O0.ends.raw.tail (3 * (m + 1)) \ (K m).openPocket)
  let prov : H1.BandProvenance R newTail :=
    { src := src1, lo := lo1, hi := hi1
      lo_lt := fun n => O0.provenance.lo_lt (3 * n)
      lt_hi := fun n => (O0.provenance.lt_hi (3 * n)).trans
        ((prov_step_lt O0.provenance (3 * n)).2.trans (prov_step_lt O0.provenance (3 * n + 1)).2)
      hi_lt := fun n => by
        change O0.provenance.hi (3 * n + 2) < O0.provenance.lo (3 * (n + 1))
        rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega]; exact O0.provenance.hi_lt (3 * n + 2)
      outside := fun n hn => by
        cases n with
        | zero => exact absurd hn (lt_irrefl 0)
        | succ m =>
          have hop_band : (K m).openPocket ⊆ H1.band R (lo1 (m + 1)) (hi1 (m + 1)) :=
            (K m).open_sub_closed.trans (K m).in_band
          have h1 : (O0.ends.raw.tail (3 * (m + 1)) \ (K m).openPocket) \ H1.band R (lo1 (m + 1)) (hi1 (m + 1)) =
              O0.ends.raw.tail (3 * (m + 1)) \ H1.band R (lo1 (m + 1)) (hi1 (m + 1)) :=
            Set.ext fun x => ⟨fun ⟨⟨ha, _⟩, hb⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨⟨ha, fun ho => hb (hop_band ho)⟩, hb⟩⟩
          exact h1.trans (H1.diff_eq_of_diff_eq (O0.provenance.outside (3 * (m + 1)) (by omega))
            (H1.band_mono R le_rfl (((prov_step_lt O0.provenance (3 * (m + 1))).2.trans
              (prov_step_lt O0.provenance (3 * (m + 1) + 1)).2).le))) }
  let T : H1.ProtectedTails R :=
    { tail := newTail, zero := rfl
      closed := fun n => Nat.casesOn n isClosed_univ fun m =>
        (O0.ends.raw.closed _).inter (K m).open_isOpen.isClosed_compl
      provenance := prov
      neat := fun n hn => by cases n with | zero => exact absurd hn (lt_irrefl 0) | succ m => exact (K m).neatNew }
  have hCum : T.Cumulative 5 := fun n hn => by
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ m =>
      have hOld : H1.InvUpTo 5 (m + 1) (O0.ends.raw.tail (3 * (m + 1))) :=
        (O0.toStage_cumulative (3 * (m + 1)) (by omega)).congr_parity (by omega)
      have hA_cl := O0.ends.raw.closed (3 * (m + 1))
      refine ⟨fun _ => pocket_inv1 hA_cl (K m) (hOld.1 (by omega)),
              fun _ => pocket_inv2 (K m) (hOld.2.1 (by omega)),
              fun _ => pocket_inv3 hA_cl (O0.ends.raw.frontier_compact _) (K m)
                (hOld.2.1 (by omega)) (hOld.2.2.2.2 (by omega)),
              fun _ => pocket_inv4 hA_cl rfl (K m) (hOld.2.2.2.1 (by omega)),
              fun _ => pocket_inv5 (K m) (hOld.2.2.2.2 (by omega))⟩
  let O : AnchoredOutput seed := T.toOutput hCum fun n hn =>
    Classical.choice (H1.neatPieceTarget_of_level (H1.neatLevelTarget_holds U) _ (T.neat n hn))
  refine ⟨O, fun B X => ?_⟩
  let w := canonicalWindows O; have hsel := canonical_selection O
  have hw0 : w.first 0 = 0 := first_zero_of_e1R2 hsel
  let m := w.middle 0; let f := w.finish 0
  have h0m : 0 < m := hw0 ▸ (hsel.1.2.2.1 0).1
  have hmf : m < f := (hsel.1.2.2.1 0).2.1
  have hf_par : f % 2 = 1 := by change w.finish 0 % 2 = 1; rw [e1a_consecutive O 0]; exact first_parity_of_e1R2 hsel 1
  have hm_par : m % 2 = 0 := by obtain ⟨k, hk⟩ := (hsel.1.2.2.1 0).2.2; have hk' : f - m = 2 * k + 1 := hk; omega
  let m' := m - 1; let f' := f - 1
  have hm_eq : m' + 1 = m := by omega
  have hf_eq : f' + 1 = f := by omega
  let Km := K m'; let Kf := K f'
  let Am := O0.ends.raw.tail (3 * (m' + 1)); let Af := O0.ends.raw.tail (3 * (f' + 1))
  have hTm : O.ends.raw.tail m = Am \ Km.openPocket := by change newTail m = _; rw [← hm_eq]
  have hTf : O.ends.raw.tail f = Af \ Kf.openPocket := by change newTail f = _; rw [← hf_eq]
  have hKm_ne : Km.closedPocket.Nonempty := ⟨(Km.embHomeo ⟨(0, 0), by simp [Half5]⟩).val, (Km.embHomeo _).property⟩
  have hKf_ne : Kf.closedPocket.Nonempty := ⟨(Kf.embHomeo ⟨(0, 0), by simp [Half5]⟩).val, (Kf.embHomeo _).property⟩
  have hY0_sub : Km.closedPocket ⊆ w.Y 0 := fun x hx => by
    change x ∈ O.ends.raw.tail (w.first 0) \ interior (O.ends.raw.tail m)
    rw [hw0, O.ends.raw.zero, hTm, interior_sdiff_pocket Km]
    exact ⟨mem_univ x, fun h => h.2 hx⟩
  have hY0_rest_closed : IsClosed (w.Y 0 \ Km.closedPocket) := by
    rw [show w.Y 0 \ Km.closedPocket = (interior Am)ᶜ from Set.ext fun x => by
      change (x ∈ O.ends.raw.tail (w.first 0) \ interior (O.ends.raw.tail m) ∧ x ∉ Km.closedPocket) ↔ x ∉ interior Am
      rw [hw0, O.ends.raw.zero, hTm, interior_sdiff_pocket Km]
      exact ⟨fun ⟨⟨_, hn⟩, hnc⟩ hI => hn ⟨hI, hnc⟩, fun hnI => ⟨⟨mem_univ x, fun h => hnI h.1⟩, fun hc => hnI (Km.in_interior hc)⟩⟩]
    exact isOpen_interior.isClosed_compl
  have hKf_in_intTm : Kf.closedPocket ⊆ interior (O.ends.raw.tail m) := by
    rw [hTm, interior_sdiff_pocket Km]
    have hAf_Am : Af ⊆ interior Am :=
      (tail_antitone (O := O0) (show 3 * (m' + 1) + 1 ≤ 3 * (f' + 1) by omega)).trans (O0.ends.raw.nested _)
    have hband_disj : Disjoint Km.closedPocket Kf.closedPocket := by
      apply disjoint_left.2; intro x hxm hxf
      have hlo_mono : ∀ a b, a ≤ b → O0.provenance.lo a ≤ O0.provenance.lo b := fun a b hab => by
        induction hab with | refl => exact le_rfl | step _ ih => exact ih.trans (prov_step_lt O0.provenance _).1.le
      have hlt_idx : hi1 (m' + 1) < lo1 (f' + 1) :=
        lt_of_lt_of_le (prov.hi_lt (m' + 1)) (hlo_mono (3 * (m' + 2)) (3 * (f' + 1)) (by omega))
      exact not_lt_of_ge (H1.level_strictMono R hlt_idx).le ((Kf.in_band hxf).1.trans (Km.in_band hxm).2)
    exact fun x hx => ⟨hAf_Am (interior_subset (Kf.in_interior hx)), fun hm => disjoint_left.1 hband_disj hm hx⟩
  have hQ0_sub : Kf.closedPocket ⊆ w.Q 0 := fun x hx => by
    change x ∈ O.ends.raw.tail m \ interior (O.ends.raw.tail f)
    rw [hTf, interior_sdiff_pocket Kf]; exact ⟨interior_subset (hKf_in_intTm hx), fun h => h.2 hx⟩
  have hQ0_rest_closed : IsClosed (w.Q 0 \ Kf.closedPocket) := by
    rw [show w.Q 0 \ Kf.closedPocket = O.ends.raw.tail m \ interior Af from Set.ext fun x => by
      change (x ∈ O.ends.raw.tail m \ interior (O.ends.raw.tail f) ∧ x ∉ Kf.closedPocket) ↔
        x ∈ O.ends.raw.tail m ∧ x ∉ interior Af
      rw [hTf, interior_sdiff_pocket Kf]
      exact ⟨fun ⟨⟨htm, hn⟩, hnc⟩ => ⟨htm, fun hI => hn ⟨hI, hnc⟩⟩,
             fun ⟨htm, hnI⟩ => ⟨⟨htm, fun h => hnI h.1⟩, fun hc => hnI (Kf.in_interior hc)⟩⟩]
    exact (O.ends.raw.closed m).inter isOpen_interior.isClosed_compl
  have hlowEnd0 : yLowerEnd O 0 = false := by unfold yLowerEnd lowerSide; rw [hw0]; decide
  have hnY : ¬ Pi1Data (yChamber O 0) :=
    not_pi1Data_pushed_pocket O (forward_Y_in_whole 0 (hsel.1.2.2.1 0).2.1.le) hY0_sub
      Km.closed_isCompact.isClosed hY0_rest_closed hKm_ne rfl <| disjoint_left.2 <| by
        rintro _ ⟨z, hzKm, rfl⟩ ⟨y, hyL, hy_eq⟩
        have hy_trk : y = smoothTrack O 0 (1, z) := (rawMotionAt O 0).injective 1 hy_eq
        subst hy_trk
        rcases hyL with ⟨w_fr, _⟩ | ⟨hcap, _⟩
        · have hfr0 : w_fr.val ∈ frontier (O.ends.raw.tail (w.first 0)) := w_fr.property
          rw [hw0, O.ends.raw.zero, frontier_univ] at hfr0; exact hfr0
        · have hr0 : ridgeDepth O 0 (yLowerEnd O 0) (smoothTrack O 0 (1, z)) = 0 := hcap.2
          rw [hlowEnd0] at hr0
          have hz0 : level U z.val = 0 := (smoothSqueeze_strict (squeezeScale_pos O 0)).injective
            ((smoothTrack_finish_level O 0 z).symm.trans ((sub_eq_zero.1 hr0).trans
              (smoothSqueeze_endpoints (squeezeScale_pos O 0) (squeezeScale_le O 0)).1.symm))
          have hdisj_m : Disjoint Km.closedPocket (sideSet U .bottom) :=
            (show otherSide (pocketSide (m' + 1)) = .bottom by unfold pocketSide; rw [hm_eq, hm_par]; rfl) ▸ Km.off_otherSide
          exact disjoint_left.1 hdisj_m hzKm ⟨z.val.val.1, Subtype.ext (Prod.ext rfl (Subtype.ext hz0.symm))⟩
  have hnQ : ¬ Pi1Data (qChamber O 0) :=
    not_pi1Data_pushed_pocket O (forward_Q_in_whole 0 (hsel.1.2.2.1 0).1.le) hQ0_sub
      Kf.closed_isCompact.isClosed hQ0_rest_closed hKf_ne rfl <| disjoint_left.2 <| by
        rintro _ ⟨z, hzKf, rfl⟩ ⟨y, hyL, hy_eq⟩
        have hy_trk : y = smoothTrack O 0 (1, z) := (rawMotionAt O 0).injective 1 hy_eq
        subst hy_trk
        rcases hyL with ⟨w_fr, hw_eq⟩ | ⟨hcap, _⟩
        · have hwz : (⟨w_fr.val, originalCut_in_whole O 0 .middle w_fr.property⟩ : whole O 0) = z :=
            (smoothTrack_embedding O 0 1).injective hw_eq
          exact (show z.val ∈ frontier (O.ends.raw.tail m) from congrArg Subtype.val hwz ▸ w_fr.property).2
            (hKf_in_intTm hzKf)
        · have hr0 : ridgeDepth O 0 (!yLowerEnd O 0) (smoothTrack O 0 (1, z)) = 0 := hcap.2
          rw [hlowEnd0, Bool.not_false] at hr0
          have hlev : level U (smoothTrack O 0 (1, z)) = 1 - squeezeScale O 0 / 2 := by
            change 1 - squeezeScale O 0 / 2 - level U (smoothTrack O 0 (1, z)) = 0 at hr0; linarith
          have hz1 : level U z.val = 1 := (smoothSqueeze_strict (squeezeScale_pos O 0)).injective
            ((smoothTrack_finish_level O 0 z).symm.trans (hlev.trans
              (smoothSqueeze_endpoints (squeezeScale_pos O 0) (squeezeScale_le O 0)).2.symm))
          have hzU : z.val.val.1 ∈ (U : Set P) := z.val.property.resolve_left fun h => not_lt_of_ge hz1.ge h
          have hdisj_f : Disjoint Kf.closedPocket (sideSet U .top) :=
            (show otherSide (pocketSide (f' + 1)) = .top by unfold pocketSide; rw [hf_eq, hf_par]; rfl) ▸ Kf.off_otherSide
          exact disjoint_left.1 hdisj_f hzKf ⟨⟨z.val.val.1, hzU⟩, Subtype.ext (Prod.ext rfl (Subtype.ext hz1.symm))⟩
  have hnYplus : ¬ Pi1Data ((jointLayoutR2 O B X).Yplus 0) :=
    fun h => hnY ((yplus_pi1Data_iff_chamber O B X 0).1 h)
  have hnQplus : ¬ Pi1Data ((jointLayoutR2 O B X).Qplus 0) :=
    fun h => hnQ ((qplus_pi1Data_iff_chamber O B X 0).1 h)
  exact ⟨hnYplus, hnQplus, fun ⟨I, hB1⟩ => hnYplus ((B1X.b1_iff_marked_groups I).1 hB1 0).2.1⟩

theorem refute_yplus_pi1Data_on_jointR2 (O0 : AnchoredOutput seed) :
    ∃ O : AnchoredOutput seed, ∀ (B X : ℕ → RelTriad U), ¬ Pi1Data ((jointLayoutR2 O B X).Yplus 0) := by
  obtain ⟨O, hO⟩ := refute_b1_and_pi1Data_on_jointR2 O0; exact ⟨O, fun B X => (hO B X).1⟩

theorem refute_qplus_pi1Data_on_jointR2 (O0 : AnchoredOutput seed) :
    ∃ O : AnchoredOutput seed, ∀ (B X : ℕ → RelTriad U), ¬ Pi1Data ((jointLayoutR2 O B X).Qplus 0) := by
  obtain ⟨O, hO⟩ := refute_b1_and_pi1Data_on_jointR2 O0; exact ⟨O, fun B X => (hO B X).2.1⟩

theorem refute_b1_on_jointR2 (O0 : AnchoredOutput seed) :
    ∃ O : AnchoredOutput seed, ∀ (B X : ℕ → RelTriad U),
      ¬ (∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I) := by
  obtain ⟨O, hO⟩ := refute_b1_and_pi1Data_on_jointR2 O0; exact ⟨O, fun B X => (hO B X).2.2⟩

theorem not_yplus_pi1Data_on_jointR2 (hO0 : Nonempty (AnchoredOutput seed)) :
    ¬ (∀ (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
        Pi1Data ((jointLayoutR2 O B X).Yplus i)) := by
  obtain ⟨O0⟩ := hO0; obtain ⟨O, hO⟩ := refute_yplus_pi1Data_on_jointR2 O0
  exact fun h => hO (yChamber O) (qChamber O) (h O (yChamber O) (qChamber O) 0)

theorem not_qplus_pi1Data_on_jointR2 (hO0 : Nonempty (AnchoredOutput seed)) :
    ¬ (∀ (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
        Pi1Data ((jointLayoutR2 O B X).Qplus i)) := by
  obtain ⟨O0⟩ := hO0; obtain ⟨O, hO⟩ := refute_qplus_pi1Data_on_jointR2 O0
  exact fun h => hO (yChamber O) (qChamber O) (h O (yChamber O) (qChamber O) 0)

theorem not_b1_on_jointR2 (hO0 : Nonempty (AnchoredOutput seed)) :
    ¬ (∀ (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
        ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I) := by
  obtain ⟨O0⟩ := hO0; obtain ⟨O, hO⟩ := refute_b1_on_jointR2 O0
  exact fun h => hO (yChamber O) (qChamber O) (h O (yChamber O) (qChamber O))

end RefuteB1
end Poincare4D.H2N
