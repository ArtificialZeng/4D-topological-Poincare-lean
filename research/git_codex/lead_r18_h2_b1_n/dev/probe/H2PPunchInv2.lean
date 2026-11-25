import H2PPunchInv5

/-! Preservation of H1 invariant `Inv2` under punching out an interior 5-ball
`B.openBall` from a closed tail `A` (`B.outerOpen ⊆ interior A`). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace ShellChartBall

variable (B : ShellChartBall U)

theorem joined_sdiff_openBall {A : Set (W U)} (hsub : B.outerOpen ⊆ interior A)
    {x y : (A \ B.openBall : Set (W U))}
    (hJ : Joined (⟨x.val, x.property.1⟩ : A) ⟨y.val, y.property.1⟩) : Joined x y := by
  have hBsub : B.ball ⊆ interior A :=
    (B.ball_subset_midClosed.trans B.midClosed_subset_outerOpen).trans hsub
  obtain ⟨γ⟩ := hJ
  by_cases hhit : ∃ t : unitInterval, (γ t).val ∈ B.ball
  · let S : Set unitInterval := {t | (γ t).val ∈ B.ball}
    have hS_closed : IsClosed S := B.isCompact_ball.isClosed.preimage (continuous_subtype_val.comp γ.continuous)
    have hS_cpt : IsCompact S := hS_closed.isCompact
    obtain ⟨t0, ht0S, ht0_min⟩ := hS_cpt.exists_isMinOn hhit continuous_id.continuousOn
    obtain ⟨t1, ht1S, ht1_max⟩ := hS_cpt.exists_isMaxOn hhit continuous_id.continuousOn
    have hnot_open (t : unitInterval) (htS : t ∈ S) (hside : ∀ s : unitInterval, s < t → s ∉ S) :
        (γ t).val ∉ B.openBall := by
      intro ho
      by_cases h0 : t = 0
      · subst h0; have : (γ 0).val = x.val := congrArg Subtype.val γ.source; rw [this] at ho; exact x.property.2 ho
      · have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm fun h => h0 (Subtype.ext h))
        have hpre : IsOpen ((fun s : unitInterval => (γ s).val) ⁻¹' B.openBall) :=
          B.isOpen_openBall.preimage (continuous_subtype_val.comp γ.continuous)
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre t ho
        let δ := min (ε / 2) ((t : ℝ) / 2)
        have hδ : 0 < δ := lt_min (by positivity) (by positivity)
        let s : unitInterval := ⟨(t : ℝ) - δ, by linarith [min_le_right (ε / 2) ((t : ℝ) / 2)], by linarith [t.property.2]⟩
        have hst : s < t := show (t : ℝ) - δ < (t : ℝ) by linarith
        have hds : dist s t < ε := by
          change |(t : ℝ) - δ - (t : ℝ)| < ε; rw [show (t : ℝ) - δ - (t : ℝ) = -δ by ring, abs_neg, abs_of_pos hδ]
          exact (min_le_left _ _).trans_lt (by linarith)
        exact hside s hst (B.openBall_subset_ball (hball hds))
    have hnot_open1 (t : unitInterval) (htS : t ∈ S) (hside : ∀ s : unitInterval, t < s → s ∉ S) :
        (γ t).val ∉ B.openBall := by
      intro ho
      by_cases h1 : t = 1
      · subst h1; have : (γ 1).val = y.val := congrArg Subtype.val γ.target; rw [this] at ho; exact y.property.2 ho
      · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h))
        have hpre : IsOpen ((fun s : unitInterval => (γ s).val) ⁻¹' B.openBall) :=
          B.isOpen_openBall.preimage (continuous_subtype_val.comp γ.continuous)
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre t ho
        let δ := min (ε / 2) ((1 - (t : ℝ)) / 2)
        have hδ : 0 < δ := lt_min (by positivity) (by positivity)
        let s : unitInterval := ⟨(t : ℝ) + δ, by linarith [t.property.1], by linarith [min_le_right (ε / 2) ((1 - (t : ℝ)) / 2)]⟩
        have hts : t < s := show (t : ℝ) < (t : ℝ) + δ by linarith
        have hds : dist s t < ε := by
          change |(t : ℝ) + δ - (t : ℝ)| < ε; rw [show (t : ℝ) + δ - (t : ℝ) = δ by ring, abs_of_pos hδ]
          exact (min_le_left _ _).trans_lt (by linarith)
        exact hside s hts (B.openBall_subset_ball (hball hds))
    have ht0_no : (γ t0).val ∉ B.openBall := hnot_open t0 ht0S fun s hst hsS => not_le_of_gt hst (ht0_min hsS)
    have ht1_no : (γ t1).val ∉ B.openBall := hnot_open1 t1 ht1S fun s hts hsS => not_le_of_gt hts (ht1_max hsS)
    let p0 : (A \ B.openBall : Set (W U)) := ⟨(γ t0).val, (γ t0).property, ht0_no⟩
    let p1 : (A \ B.openBall : Set (W U)) := ⟨(γ t1).val, (γ t1).property, ht1_no⟩
    have hJ0 : Joined x p0 := by
      refine ⟨{
        toFun := fun u => ⟨(γ ⟨(u : ℝ) * (t0 : ℝ), mul_nonneg u.property.1 t0.property.1,
          mul_le_one₀ u.property.2 t0.property.1 t0.property.2⟩).val, (γ _).property, ?_⟩
        continuous_toFun := (continuous_subtype_val.comp (γ.continuous.comp
          ((continuous_subtype_val.mul continuous_const).subtype_mk _))).subtype_mk _
        source' := Subtype.ext (by simp [γ.source])
        target' := Subtype.ext (by simp) }⟩
      by_cases hu : (u : ℝ) * (t0 : ℝ) < (t0 : ℝ)
      · exact fun ho => not_le_of_gt (show (⟨(u : ℝ) * (t0 : ℝ), _⟩ : unitInterval) < t0 from hu)
          (ht0_min (B.openBall_subset_ball ho))
      · have heq : (⟨(u : ℝ) * (t0 : ℝ), _⟩ : unitInterval) = t0 :=
          Subtype.ext (le_antisymm (mul_le_of_le_one_left t0.property.1 u.property.2) (not_lt.1 hu))
        simpa only [heq] using ht0_no
    have hJ1 : Joined p1 y := by
      refine ⟨{
        toFun := fun u => ⟨(γ ⟨(t1 : ℝ) + (u : ℝ) * (1 - (t1 : ℝ)),
          by nlinarith [u.property.1, t1.property.1, t1.property.2],
          by nlinarith [u.property.2, t1.property.1, t1.property.2]⟩).val, (γ _).property, ?_⟩
        continuous_toFun := (continuous_subtype_val.comp (γ.continuous.comp
          ((continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _))).subtype_mk _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp [γ.target]) }⟩
      by_cases hu : (t1 : ℝ) < (t1 : ℝ) + (u : ℝ) * (1 - (t1 : ℝ))
      · exact fun ho => not_le_of_gt (show t1 < (⟨(t1 : ℝ) + (u : ℝ) * (1 - (t1 : ℝ)), _⟩ : unitInterval) from hu)
          (ht1_max (B.openBall_subset_ball ho))
      · have heq : (⟨(t1 : ℝ) + (u : ℝ) * (1 - (t1 : ℝ)), _⟩ : unitInterval) = t1 :=
          Subtype.ext (le_antisymm (not_lt.1 hu) (by nlinarith [u.property.1, t1.property.2]))
        simpa only [heq] using ht1_no
    have hJmid : Joined p0 p1 := by
      haveI : PathConnectedSpace (B.sphere : Set (W U)) :=
        (simplyConnected_iff_paths_homotopic.1 B.sphere_simplyConnected).1
      have h0s : p0.val ∈ B.sphere := B.ball_sdiff_openBall ▸ ⟨ht0S, ht0_no⟩
      have h1s : p1.val ∈ B.sphere := B.ball_sdiff_openBall ▸ ⟨ht1S, ht1_no⟩
      obtain ⟨δ⟩ := PathConnectedSpace.joined (⟨p0.val, h0s⟩ : B.sphere) ⟨p1.val, h1s⟩
      let incS : C(B.sphere, (A \ B.openBall : Set (W U))) :=
        ⟨fun z => ⟨z.val, interior_subset (hBsub (B.ball_sdiff_openBall.symm ▸ z.property).1),
          (B.ball_sdiff_openBall.symm ▸ z.property).2⟩, continuous_subtype_val.subtype_mk _⟩
      exact ⟨(δ.map incS.continuous).cast rfl rfl⟩
    exact hJ0.trans (hJmid.trans hJ1)
  · push Not at hhit
    exact ⟨{
      toFun := fun t => ⟨(γ t).val, (γ t).property, fun ho => hhit t (B.openBall_subset_ball ho)⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : A => z.val) γ.source)
      target' := Subtype.ext (congrArg (fun z : A => z.val) γ.target) }⟩

theorem inv2_sdiff_openBall {A : Set (W U)} (hsub : B.outerOpen ⊆ interior A)
    (h2 : H1.Inv2 A) : H1.Inv2 (A \ B.openBall) := by
  have hside (V : Set (W U)) (hV : V ⊆ cylinderBoundary U) (hE : H1.EndComponents V A) :
      H1.EndComponents V (A \ B.openBall) := by
    have hdisV : Disjoint B.openBall V :=
      B.outerOpen_off_bdry.mono ((B.openBall_subset_ball.trans B.ball_subset_midClosed).trans B.midClosed_subset_outerOpen) hV
    constructor
    · intro y
      obtain ⟨x, hxJ⟩ := hE.1 ⟨y.val, y.property.1⟩
      have hxno : x.val.val ∉ B.openBall := fun ho => disjoint_left.1 hdisV ho x.property
      refine ⟨⟨⟨x.val.val, x.val.property, hxno⟩, x.property⟩, B.joined_sdiff_openBall hsub hxJ⟩
    · intro x y hJ
      let xA : {w : A | w.val ∈ V} := ⟨⟨x.val.val, x.val.property.1⟩, x.property⟩
      let yA : {w : A | w.val ∈ V} := ⟨⟨y.val.val, y.val.property.1⟩, y.property⟩
      obtain ⟨γ⟩ := hJ
      have hJA : Joined xA.val yA.val := ⟨{
        toFun := fun t => ⟨(γ t).val, (γ t).property.1⟩
        continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (fun z : (A \ B.openBall : Set (W U)) => z.val) γ.source)
        target' := Subtype.ext (congrArg (fun z : (A \ B.openBall : Set (W U)) => z.val) γ.target) }⟩
      obtain ⟨δ⟩ := hE.2 xA yA hJA
      exact ⟨{
        toFun := fun t => ⟨⟨(δ t).val.val, (δ t).val.property, fun ho => disjoint_left.1 hdisV ho (δ t).property⟩, (δ t).property⟩
        continuous_toFun := (((continuous_subtype_val.comp (continuous_subtype_val.comp δ.continuous)).subtype_mk _).subtype_mk _)
        source' := Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) δ.source))
        target' := Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) δ.target)) }⟩
  exact ⟨hside _ subset_union_left h2.1, hside _ subset_union_right h2.2⟩

end ShellChartBall

end Poincare4D.H2N
