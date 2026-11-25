import H2PPunchOutput

/-! Compiled refutation of graded clauses (b), (c), and gate root T1 on layout R2 as frozen.
For every `seed`, `O : AnchoredOutput seed`, `B`, `X`, the punched `O' := (buildPunchedOutput O).output`
fails `Pi1Data ((jointLayoutR2 O' B X).Yplus i)` AND `Pi1Data ((jointLayoutR2 O' B X).Qplus i)`
at every `i : ℕ` (including `i = 0`). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem not_pi1Data_of_clopen_off_lower {Z : RelTriad U} {C R : Set (W U)}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hR_cl : IsClosed R) (hdis : Disjoint C R)
    (hcov : Z.carrier = C ∪ R) (hlo : Disjoint C Z.lower) : ¬ Pi1Data Z := by
  intro hPi
  obtain ⟨x0, hx0⟩ := hC_ne
  obtain ⟨y, ⟨γ⟩⟩ := hPi.lower_meets ⟨x0, hcov ▸ Or.inl hx0⟩
  have hcont : Continuous (fun t : unitInterval => (γ t).val) :=
    continuous_subtype_val.comp γ.continuous
  let S₁ : Set unitInterval := (fun t => (γ t).val) ⁻¹' C
  let S₂ : Set unitInterval := (fun t => (γ t).val) ⁻¹' R
  have hS1_cl : IsClosed S₁ := hC_cl.preimage hcont
  have hS2_cl : IsClosed S₂ := hR_cl.preimage hcont
  have hS_dis : Disjoint S₁ S₂ := hdis.preimage _
  have hS_cov : S₁ ∪ S₂ = univ := eq_univ_of_forall fun t => hcov ▸ (γ t).property
  have hS1_op : IsOpen S₁ := by
    have : S₁ = S₂ᶜ := by
      ext t; exact ⟨fun h1 h2 => disjoint_left.1 hdis h1 h2, fun h2 => (hcov ▸ (γ t).property).resolve_right h2⟩
    rw [this]; exact hS2_cl.isOpen_compl
  have hS2_op : IsOpen S₂ := by
    have : S₂ = S₁ᶜ := by
      ext t; exact ⟨fun h2 h1 => disjoint_left.1 hdis h1 h2, fun h1 => (hcov ▸ (γ t).property).resolve_left h1⟩
    rw [this]; exact hS1_cl.isOpen_compl
  rcases isPreconnected_univ.subset_or_subset hS1_op hS2_op hS_dis (by rw [hS_cov]) with h1 | h2
  · have h1_mem : (γ 1).val ∈ C := h1 (mem_univ (1 : unitInterval))
    have hγ1 : (γ 1).val = y.val := congrArg (fun z : Z.carrier => z.val) γ.target
    rw [hγ1] at h1_mem
    exact disjoint_left.1 hlo h1_mem y.property
  · have h0_mem : (γ 0).val ∈ R := h2 (mem_univ (0 : unitInterval))
    have hγ0 : (γ 0).val = x0 := congrArg (fun z : Z.carrier => z.val) γ.source
    rw [hγ0] at h0_mem
    exact disjoint_left.1 hdis hx0 h0_mem

private theorem level_mem_boundary_of_zero_or_one {x : W U} (h : level U x = 0 ∨ level U x = 1) :
    x ∈ cylinderBoundary U := by
  rcases h with h0 | h1
  · exact Or.inl ⟨x.val.1, Subtype.ext (Prod.ext rfl (Subtype.ext h0.symm))⟩
  · have h1' : (x.val.2 : ℝ) = 1 := h1
    have hxU : x.val.1 ∈ (U : Set P) := x.property.resolve_left (fun hlt => by
      have : (x.val.2 : ℝ) < 1 := hlt; linarith)
    exact Or.inr ⟨⟨x.val.1, hxU⟩, Subtype.ext (Prod.ext rfl (Subtype.ext h1.symm))⟩

private theorem ridgeDepth_zero_implies_boundary (O : AnchoredOutput seed) (i : ℕ) (s : Bool)
    {x : W U} (hxW : x ∈ whole O i)
    (h0 : ridgeDepth O i s (smoothTrack O i (1, ⟨x, hxW⟩)) = 0) :
    x ∈ cylinderBoundary U := by
  have hb := squeezeScale_pos O i
  have hl := squeezeScale_le O i
  have hlev : level U (smoothTrack O i (1, ⟨x, hxW⟩)) = smoothSqueeze (squeezeScale O i) (level U x) :=
    smoothTrack_finish_level O i ⟨x, hxW⟩
  apply level_mem_boundary_of_zero_or_one
  cases s with
  | false =>
    have h1 : level U (smoothTrack O i (1, ⟨x, hxW⟩)) = squeezeScale O i / 2 := sub_eq_zero.1 h0
    exact Or.inl ((smoothSqueeze_strict hb).injective (hlev.symm.trans (h1.trans (smoothSqueeze_endpoints hb hl).1.symm)))
  | true =>
    have h1 : level U (smoothTrack O i (1, ⟨x, hxW⟩)) = 1 - squeezeScale O i / 2 := by
      have h' : 1 - squeezeScale O i / 2 - level U (smoothTrack O i (1, ⟨x, hxW⟩)) = 0 := h0
      linarith
    exact Or.inr ((smoothSqueeze_strict hb).injective (hlev.symm.trans (h1.trans (smoothSqueeze_endpoints hb hl).2.symm)))

private theorem punched_chamber_not_pi1Data (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    let P := buildPunchedOutput O
    ¬ Pi1Data ((jointLayoutR2 P.output B X).Yplus i) ∧
    ¬ Pi1Data ((jointLayoutR2 P.output B X).Qplus i) := by
  let Pdata := buildPunchedOutput O
  let O' := Pdata.output
  let w := canonicalWindows O'
  let E := jointPushR2 O' B X i
  have hfm : w.first i < w.middle i := ((canonical_selection O').1.2.2.1 i).1
  have hmf : w.middle i < w.finish i := ((canonical_selection O').1.2.2.1 i).2.1
  have hemb : IsClosedEmbedding (fun x : w.whole i => E.push (1, x)) := E.embedding 1
  have hstep {k n : ℕ} (hkn : k < n) (S : ChamberSpec O' i) (Slabs : RelTriad U)
      (Wset : Set (W U)) (hWset : Wset = O'.ends.raw.tail k \ interior (O'.ends.raw.tail n))
      (hW_in : Wset ⊆ w.whole i)
      (hS_car : S.carrier = (fun x : Wset => smoothTrack O' i (1, ⟨x.val, hW_in x.property⟩)) '' univ)
      (hcut_eq : cutIndex O' i S.lowerCut = k)
      (hd : Disjoint (markImage (rawMotionAt O' i) S.rawMarking).carrier Slabs.carrier) :
      ¬ Pi1Data (disjointTriadUnion (markImage (rawMotionAt O' i) S.rawMarking) Slabs hd) := by
    have hn_pos : 0 < n := Nat.zero_lt_of_lt hkn
    let Bn := Pdata.ballAt n
    obtain ⟨A, hAcl, hBn_intA, htail_n⟩ := Pdata.tail_eq n hn_pos
    have hBn_early : Bn.outerOpen ⊆ interior (O'.ends.raw.tail k) := Pdata.ball_in_earlier k n hkn
    have hBn_ball_sub : Bn.ball ⊆ Bn.outerOpen :=
      Bn.ball_subset_midClosed.trans Bn.midClosed_subset_outerOpen
    have hint_n : interior (O'.ends.raw.tail n) = interior A \ Bn.ball := by
      rw [htail_n]
      have hBsub : Bn.ball ⊆ interior A := hBn_ball_sub.trans hBn_intA
      have hfr := Bn.frontier_sdiff_openBall hAcl hBn_intA
      refine Subset.antisymm ?_ (interior_maximal (fun x hx =>
        ⟨interior_subset hx.1, fun ho => hx.2 (Bn.openBall_subset_ball ho)⟩)
        (isOpen_interior.sdiff Bn.isCompact_ball.isClosed))
      intro x hx
      refine ⟨interior_mono diff_subset hx, fun hxB => ?_⟩
      by_cases hxo : x ∈ Bn.openBall
      · exact (interior_subset hx).2 hxo
      · have hxs : x ∈ Bn.sphere := Bn.ball_sdiff_openBall ▸ ⟨hxB, hxo⟩
        have hxf : x ∈ frontier (A \ Bn.openBall) := hfr ▸ Or.inr hxs
        exact hxf.2 hx
    have hball_in_W : Bn.ball ⊆ Wset := fun x hx => by
      rw [hWset]; refine ⟨interior_subset (hBn_early (hBn_ball_sub hx)), fun hi => ?_⟩
      rw [hint_n] at hi; exact hi.2 hx
    have hW_sdiff_cl : IsClosed (Wset \ Bn.ball) := by
      have heq : Wset \ Bn.ball = Wset \ Bn.outerOpen := by
        ext x; constructor
        · rintro ⟨hxW, hnb⟩
          refine ⟨hxW, fun ho => ?_⟩
          rw [hWset] at hxW
          exact hxW.2 (hint_n ▸ ⟨hBn_intA ho, hnb⟩)
        · rintro ⟨hxW, hno⟩; exact ⟨hxW, fun hb => hno (hBn_ball_sub hb)⟩
      rw [heq, hWset]
      exact ((O'.ends.raw.closed k).sdiff isOpen_interior).sdiff Bn.isOpen_outerOpen
    let push1 : w.whole i → W U := fun x => E.push (1, x)
    let C : Set (W U) := push1 '' (Subtype.val ⁻¹' Bn.ball)
    let R0 : Set (W U) := push1 '' (Subtype.val ⁻¹' (Wset \ Bn.ball))
    let R : Set (W U) := R0 ∪ Slabs.carrier
    have hC_ne : C.Nonempty :=
      ⟨push1 ⟨Bn.center, hW_in (hball_in_W (Bn.openBall_subset_ball Bn.center_mem_openBall))⟩,
        mem_image_of_mem _ (Bn.openBall_subset_ball Bn.center_mem_openBall)⟩
    have hC_cl : IsClosed C := hemb.isClosedMap _ (Bn.isCompact_ball.isClosed.preimage continuous_subtype_val)
    have hR_cl : IsClosed R := (hemb.isClosedMap _ (hW_sdiff_cl.preimage continuous_subtype_val)).union Slabs.compact.isClosed
    have hch_eq : (markImage (rawMotionAt O' i) S.rawMarking).carrier = push1 '' (Subtype.val ⁻¹' Wset) := by
      change (rawMotionAt O' i).finish '' S.carrier = _
      rw [hS_car, ← image_comp]
      ext z; constructor
      · rintro ⟨x, _, rfl⟩; exact ⟨⟨x.val, hW_in x.property⟩, x.property, rfl⟩
      · rintro ⟨x, hxW, rfl⟩; exact ⟨⟨x.val, hxW⟩, mem_univ _, rfl⟩
    have hC_sub_ch : C ⊆ (markImage (rawMotionAt O' i) S.rawMarking).carrier := by
      rw [hch_eq]; exact image_mono (preimage_mono hball_in_W)
    have hdis : Disjoint C R := by
      refine disjoint_union_right.2 ⟨?_, hd.mono_left hC_sub_ch⟩
      refine disjoint_left.2 ?_
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have h12 : x₁ = x₂ := hemb.injective heq.symm
      rw [h12] at hx₁; exact hx₂.2 hx₁
    have hcov : (disjointTriadUnion (markImage (rawMotionAt O' i) S.rawMarking) Slabs hd).carrier = C ∪ R := by
      change (markImage (rawMotionAt O' i) S.rawMarking).carrier ∪ Slabs.carrier = C ∪ (R0 ∪ Slabs.carrier)
      rw [← union_assoc, hch_eq]; congr 1
      rw [← image_union]; congr 1
      ext x; simp only [mem_preimage, mem_union, mem_diff]
      exact ⟨fun hx => by by_cases h : x.val ∈ Bn.ball <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩],
             fun h => h.elim (fun hb => hball_in_W hb) And.left⟩
    have hlo : Disjoint C (disjointTriadUnion (markImage (rawMotionAt O' i) S.rawMarking) Slabs hd).lower := by
      change Disjoint C ((markImage (rawMotionAt O' i) S.rawMarking).lower ∪ Slabs.lower)
      refine disjoint_union_right.2 ⟨?_, (hd.mono_left hC_sub_ch).mono_right Slabs.lower_in⟩
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hxB, rfl⟩ ⟨y, hyLo, hyEq⟩
      have hsm_eq : smoothTrack O' i (1, x) = y := (rawMotionAt_homeo O' i).injective hyEq.symm
      rcases hyLo with ⟨z, hzEq⟩ | ⟨⟨_, hdepth⟩, _⟩
      · have hzx : (⟨z.val, forward_cut_in_whole O' i S.lowerCut z.property⟩ : w.whole i) = x := by
          apply hemb.injective
          change (rawMotionAt O' i).finish (smoothTrack O' i (1, _)) = (rawMotionAt O' i).finish (smoothTrack O' i (1, x))
          rw [hsm_eq, hzEq]
        have hxF : x.val ∈ frontier (O'.ends.raw.tail k) := by
          have hzF := z.property; rw [hcut_eq] at hzF
          rwa [← congrArg Subtype.val hzx]
        exact hxF.2 (hBn_early (hBn_ball_sub hxB))
      · rw [← hsm_eq] at hdepth
        exact disjoint_left.1 Bn.outerOpen_off_bdry (hBn_ball_sub hxB)
          (ridgeDepth_zero_implies_boundary O' i S.lowerEnd x.property hdepth)
    exact not_pi1Data_of_clopen_off_lower hC_ne hC_cl hR_cl hdis hcov hlo
  constructor
  · exact hstep hfm (ySpec O' i) (ySlabMarksOf (designedFitR2 O') i) (w.Y i) rfl
      (forward_Y_in_whole i hmf.le) (by ext z; simp [ySpec, rawY]) rfl _
  · exact hstep hmf (qSpec O' i) (qSlabMarksOf (designedFitR2 O') i) (w.Q i) rfl
      (forward_Q_in_whole i hfm.le) (by ext z; simp [qSpec, rawQ]) rfl _

/-- Compiled refutation witness: for every `O`, `B`, `X`, there exists a valid
`O' : AnchoredOutput seed` whose `Yplus i` and `Qplus i` both fail `Pi1Data` at every `i : ℕ`. -/
theorem exists_output_not_pi1Data_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ∃ O' : AnchoredOutput seed, ∀ i : ℕ,
      ¬ Pi1Data ((jointLayoutR2 O' B X).Yplus i) ∧ ¬ Pi1Data ((jointLayoutR2 O' B X).Qplus i) :=
  ⟨(buildPunchedOutput O).output, fun i => punched_chamber_not_pi1Data O B X i⟩

/-- Compiled refutation of graded clause (b) on layout R2 as frozen. -/
theorem not_all_yplus_pi1Data_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ¬ (∀ (O' : AnchoredOutput seed) (i : ℕ), Pi1Data ((jointLayoutR2 O' B X).Yplus i)) := by
  intro hall
  obtain ⟨O', hfail⟩ := exists_output_not_pi1Data_on_jointR2 O B X
  exact (hfail 0).1 (hall O' 0)

/-- Compiled refutation of graded clause (c) on layout R2 as frozen. -/
theorem not_all_qplus_pi1Data_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ¬ (∀ (O' : AnchoredOutput seed) (i : ℕ), Pi1Data ((jointLayoutR2 O' B X).Qplus i)) := by
  intro hall
  obtain ⟨O', hfail⟩ := exists_output_not_pi1Data_on_jointR2 O B X
  exact (hfail 0).2 (hall O' 0)

/-- Compiled refutation of gate root T1 (`b1_on_jointR2`) on layout R2 as frozen. -/
theorem not_all_b1_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ¬ (∀ O' : AnchoredOutput seed,
      ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O' B X i), B1TargetR2 (jointLayoutR2 O' B X) I) := by
  intro hall
  obtain ⟨O', hfail⟩ := exists_output_not_pi1Data_on_jointR2 O B X
  obtain ⟨I, hB1⟩ := hall O'
  exact (hfail 0).1 (hB1 0).2.2.2.2.1

end Poincare4D.H2N
