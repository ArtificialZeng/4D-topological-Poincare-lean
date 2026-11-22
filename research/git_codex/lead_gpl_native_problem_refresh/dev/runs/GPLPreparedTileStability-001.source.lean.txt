import GPLRefreshStatements

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}

/-- A genuine jointly smooth parameter family with one support for all
parameters and a marked lift to the literal native carrier. -/
structure SupportedVariation (P : Problem D S T) where
  parameters : Set E
  parameters_open : IsOpen parameters
  zero_mem : 0 ∈ parameters
  H : E → M.Space ≃ₜ M.Space
  lift : E → X ≃ₜ X
  marking : ∀ v y, M.into (lift v y) = H v (M.into y)
  initial : H 0 = Homeomorph.refl M.Space
  support : Set M.Space
  compact_support : IsCompact support
  support_region : support ⊆ P.region \ P.fixedSet
  fixed : ∀ v y, y ∉ support → H v y = y
  joint : Continuous (fun p : E × M.Space => H p.1 p.2)
  smooth_chart : ∀ v ∈ parameters, ∀ j y, y ∈ (M.charts.chart j).source →
    H v y ∈ (M.charts.chart j).source →
    ContDiffAt ℝ ∞
      (fun p : E × E => M.charts.chart j (H p.1 ((M.charts.chart j).symm p.2)))
      (v, M.charts.chart j y)

/-- A previously prepared compact tile in the original source charts and one
actual common ambient chart, witnessed by the original piece germs. -/
structure PreparedTile (S : ImmersedSurface M f) (T : ImmersedSurface M g) (D : Geometry M) where
  first : Piece D S
  second : Piece D T
  same_slot : second.slot = first.slot
  pairs : Set E
  compact : IsCompact pairs
  source_pairs : pairs ⊆
    ((S.source.chart first.center) '' first.compactSet) ×ˢ
      ((T.source.chart second.center) '' second.compactSet)
  prepared : ∀ p ∈ pairs, first.extension p.1 = second.extension p.2 →
    SheetTransverse first.extension second.extension p.1 p.2

/-- Chart membership and transverse rank at each actual moved incidence on a
tile, using literal reads in the original two source charts. -/
def PreparedTile.preserves {P : Problem D S T} (I : PreparedTile S T D)
    (V : SupportedVariation P) (v : E) : Prop :=
  let u := S.source.chart I.first.center
  let w := T.source.chart I.second.center
  let c := M.charts.chart (D.atlas.anchor I.first.slot)
  ∀ p ∈ I.pairs, M.into (moved (V.lift v) f (u.symm p.1)) ∈ c.source ∧
    (moved (V.lift v) f (u.symm p.1) = g (w.symm p.2) →
      SheetTransverse (c ∘ M.into ∘ moved (V.lift v) f ∘ u.symm)
        (c ∘ M.into ∘ g ∘ w.symm) p.1 p.2)

theorem PreparedTile.exists_c1_preservation {P : Problem D S T}
    (I : PreparedTile S T D) (V : SupportedVariation P) :
    ∃ δ > 0, ∀ v : E, ‖v‖ < δ → v ∈ V.parameters ∧ I.preserves V v := by
  let p := I.first
  let q := I.second
  let u := S.source.chart p.center
  let w := T.source.chart q.center
  let j := D.atlas.anchor p.slot
  let c := M.charts.chart j
  let read : ℂ → M.Space := M.into ∘ f ∘ u.symm
  let act : E × E → E := fun vz => c (V.H vz.1 (c.symm vz.2))
  let newPoint : E × ℂ → M.Space := fun vz => V.H vz.1 (read vz.2)
  let F : E × ℂ → E := c ∘ newPoint
  let O₀ : Set (E × ℂ) := Prod.fst ⁻¹' V.parameters ∩ Prod.snd ⁻¹' p.parameterOpen
  let O := O₀ ∩ newPoint ⁻¹' c.source
  let K := Prod.fst '' I.pairs
  have hK : IsCompact K := I.compact.image continuous_fst
  have hparam (z : ℂ) (hz : z ∈ K) : z ∈ p.parameterOpen := by
    obtain ⟨a, ha, rfl⟩ := hz
    exact p.parameter_cover (I.source_pairs ha).1
  have hread : ContinuousOn read p.parameterOpen :=
    (M.into.continuous.comp f.continuous).comp_continuousOn
      (u.continuousOn_symm.mono p.in_target)
  have hnew : ContinuousOn newPoint O₀ :=
    V.joint.comp_continuousOn
      (continuous_fst.continuousOn.prodMk
        (hread.comp continuous_snd.continuousOn (fun _ hz => hz.2)))
  have hO₀ : IsOpen O₀ :=
    (V.parameters_open.preimage continuous_fst).inter (p.open_parameter.preimage continuous_snd)
  have hO : IsOpen O := hnew.isOpen_inter_preimage hO₀ c.open_source
  have h0 : ({0} : Set E) ×ˢ K ⊆ O := by
    rintro ⟨v, z⟩ ⟨hv, hz⟩
    have hv0 : v = 0 := hv
    subst v
    have hpz := hparam z hz
    refine ⟨⟨V.zero_mem, hpz⟩, ?_⟩
    change V.H 0 (read z) ∈ c.source
    rw [V.initial]
    exact p.image_in_chart z hpz
  have hF : ContDiffOn ℝ ∞ F O := by
    intro vz hvz
    have ho : read vz.2 ∈ c.source := p.image_in_chart vz.2 hvz.1.2
    have hn : V.H vz.1 (read vz.2) ∈ c.source := hvz.2
    have he : p.extension vz.2 = c (read vz.2) := p.coordinates hvz.1.2
    have ha : ContDiffAt ℝ ∞ act (vz.1, c (read vz.2)) :=
      V.smooth_chart vz.1 hvz.1.1 j (read vz.2) ho hn
    rw [← he] at ha
    have hpull : ContDiff ℝ ∞ (fun y : E × ℂ => (y.1, p.extension y.2)) :=
      contDiff_fst.prodMk (p.smooth_extension.comp contDiff_snd)
    apply ((ha.comp vz hpull.contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(p.open_parameter.preimage continuous_snd).mem_nhds hvz.1.2] with y hy
    have hy' : y.2 ∈ p.parameterOpen := hy
    have he' : p.extension y.2 = c (read y.2) := p.coordinates hy'
    have ho' : read y.2 ∈ c.source := p.image_in_chart y.2 hy'
    change c (V.H y.1 (read y.2)) = c (V.H y.1 (c.symm (p.extension y.2)))
    rw [he', c.left_inv ho']
  obtain ⟨m, R, d, hm, _, hd, _, _, _, stable⟩ := c1_sheet_stability I.compact
    (p.smooth_extension.of_le (by simp)) (q.smooth_extension.of_le (by simp)) I.prepared
  have htol : 0 < min (m / 2) d := lt_min (half_pos hm) hd
  obtain ⟨δ, hδ, hcontrol⟩ := uniform_c1_local F hO hF hK h0 htol
  obtain ⟨U, N, hU, _, h0U, hKN, hUN⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : E))) hK hO h0
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0U (mem_singleton _)))
  obtain ⟨s, hs, hsV⟩ := Metric.mem_nhds_iff.mp (V.parameters_open.mem_nhds V.zero_mem)
  refine ⟨min δ (min r s), lt_min hδ (lt_min hr hs), fun v hv => ⟨?_, ?_⟩⟩
  · exact hsV (mem_ball_zero_iff.mpr
      (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  · intro a ha
    have hvδ := hv.trans_le (min_le_left _ _)
    have hvU := hrU (mem_ball_zero_iff.mpr
      (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have hpK : a.1 ∈ K := ⟨a, ha, rfl⟩
    have hpO : (v, a.1) ∈ O := hUN ⟨hvU, hKN hpK⟩
    have hnative (z : ℂ) : (c ∘ M.into ∘ moved (V.lift v) f ∘ u.symm) z = F (v, z) := by
      change c (M.into (V.lift v (f (u.symm z)))) = c (V.H v (read z))
      rw [V.marking]
      rfl
    refine ⟨?_, fun hi => ?_⟩
    · change M.into (V.lift v (f (u.symm a.1))) ∈ c.source
      rw [V.marking]
      exact hpO.2
    have hzero (b : E) (hb : b ∈ I.pairs) :
        (fun z => F (0, z)) =ᶠ[nhds b.1] p.extension := by
      have hpz := hparam b.1 (mem_image_of_mem Prod.fst hb)
      filter_upwards [p.open_parameter.mem_nhds hpz] with z hz
      change c (V.H 0 (read z)) = p.extension z
      rw [V.initial, Homeomorph.refl_apply]
      exact (p.coordinates hz).symm
    have hsecond : q.extension =ᶠ[nhds a.2] c ∘ M.into ∘ g ∘ w.symm := by
      have hqz := q.parameter_cover (I.source_pairs ha).2
      filter_upwards [q.open_parameter.mem_nhds hqz] with z hz
      have he := q.coordinates hz
      change q.extension z = (M.charts.chart (D.atlas.anchor q.slot)) (M.into (g (w.symm z))) at he
      rw [show q.slot = p.slot from I.same_slot] at he
      exact he
    have hvals (b : E) (hb : b ∈ I.pairs) : ‖F (v, b.1) - p.extension b.1‖ < m / 2 := by
      have h := (hcontrol v hvδ b.1 (mem_image_of_mem Prod.fst hb)).1
      rw [(hzero b hb).eq_of_nhds] at h
      exact h.trans_le (min_le_left _ _)
    have hders (b : E) (hb : b ∈ I.pairs) :
        ‖fderiv ℝ (fun z => F (v, z)) b.1 - fderiv ℝ p.extension b.1‖ < d := by
      have h := (hcontrol v hvδ b.1 (mem_image_of_mem Prod.fst hb)).2
      rw [(hzero b hb).fderiv_eq] at h
      exact h.trans_le (min_le_right _ _)
    have heq : F (v, a.1) = q.extension a.2 := by
      rw [← hnative, hsecond.eq_of_nhds]
      exact congrArg (fun y => c (M.into y)) hi
    have htrans := stable (fun z => F (v, z)) hvals hders a ha heq
    unfold SheetTransverse at htrans ⊢
    rw [← hsecond.fderiv_eq]
    rw [show (c ∘ M.into ∘ moved (V.lift v) f ∘ u.symm) = (fun z => F (v, z)) from funext hnative]
    exact htrans

/-- The preservation radius is simultaneous for any finite family of
previously prepared native coordinate tiles under the same variation. -/
theorem finite_prepared_tiles_c1 {P : Problem D S T} {n : ℕ}
    (I : Fin n → PreparedTile S T D) (V : SupportedVariation P) :
    ∃ δ > 0, ∀ v : E, ‖v‖ < δ → v ∈ V.parameters ∧ ∀ i, (I i).preserves V v := by
  obtain ⟨δ₀, hδ₀, hδ₀U⟩ := Metric.mem_nhds_iff.mp (V.parameters_open.mem_nhds V.zero_mem)
  have hfinite (s : Finset (Fin n)) : ∃ δ > 0, ∀ v : E, ‖v‖ < δ →
      v ∈ V.parameters ∧ ∀ i ∈ s, (I i).preserves V v := by
    induction s using Finset.induction_on with
    | empty => exact ⟨δ₀, hδ₀, fun v hv => ⟨hδ₀U (mem_ball_zero_iff.mpr hv), by simp⟩⟩
    | @insert i s _ ih =>
      obtain ⟨r, hr, hri⟩ := (I i).exists_c1_preservation V
      obtain ⟨δ, hδ, hδs⟩ := ih
      refine ⟨min r δ, lt_min hr hδ, fun v hv => ?_⟩
      have hsmall := hδs v (hv.trans_le (min_le_right _ _))
      refine ⟨hsmall.1, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hri v (hv.trans_le (min_le_left _ _))).2
      · exact hsmall.2 j hj
  obtain ⟨δ, hδ, hstable⟩ := hfinite Finset.univ
  refine ⟨δ, hδ, fun v hv => ⟨(hstable v hv).1, fun i => (hstable v hv).2 i (Finset.mem_univ i)⟩⟩

end Poincare4D.GPL.Global
