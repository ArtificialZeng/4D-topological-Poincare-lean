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

/-- The compact first-piece images have one positive margin in the stored
metric, each in its own original ambient chart. -/
theorem firstChartMargin_holds (P : Problem D S T) : firstChartMarginTarget P := by
  let : MetricSpace M.Space := D.metric
  have hpiece (i : Fin P.first.count) : ∃ r > 0,
      ∀ a ∈ (P.first.piece i).compactSet, ∀ y, dist y (M.into (f a)) < r →
        y ∈ (M.charts.chart (D.atlas.anchor (P.first.piece i).slot)).source := by
    let p := P.first.piece i
    let u := S.source.chart p.center
    let c := M.charts.chart (D.atlas.anchor p.slot)
    let K := (M.into ∘ f) '' p.compactSet
    have hc : @IsCompact M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace K := by
      rw [D.compatible]
      exact p.compact.image (M.into.continuous.comp f.continuous)
    have ho : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace c.source := by
      rw [D.compatible]
      exact c.open_source
    have hsub : K ⊆ c.source := by
      rintro y ⟨a, ha, rfl⟩
      have h := p.image_in_chart (u a) (p.parameter_cover ⟨a, ha, rfl⟩)
      change M.into (f (u.symm (u a))) ∈ c.source at h
      rwa [u.left_inv (p.in_source ha)] at h
    obtain ⟨r, hr, hK⟩ := hc.exists_thickening_subset_open ho hsub
    exact ⟨r, hr, fun a ha y hy => hK (mem_thickening_iff.mpr ⟨_, ⟨a, ha, rfl⟩, hy⟩)⟩
  choose r hr hcover using hpiece
  have hmin (s : Finset (Fin P.first.count)) : ∃ δ > 0, ∀ i ∈ s, δ ≤ r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨δ, hδ, hδs⟩ := ih
      refine ⟨min (r i) δ, lt_min (hr i) hδ, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hδs j hj)
  obtain ⟨δ, hδ, hδall⟩ := hmin Finset.univ
  exact ⟨δ, hδ, fun i a ha y hy => hcover i a ha y
    (hy.trans_le (hδall i (Finset.mem_univ i)))⟩

/-- Rebuild one first piece in exactly its original source centre and ambient
slot, using the actual time-one chart action on an open parameter domain. -/
theorem refresh_firstPiece {k : X ≃ₜ X} {S' : ImmersedSurface M (moved k f)}
    (p : Piece D S) (hSame : S'.source = S.source)
    (H : ℝ → M.Space ≃ₜ M.Space) (hs : SmoothCharts M H)
    (hm : ∀ y, M.into (k y) = H 1 (M.into y))
    (hcap : ∀ a ∈ p.compactSet, H 1 (M.into (f a)) ∈
      (M.charts.chart (D.atlas.anchor p.slot)).source) :
    ∃ q : Piece D S', q.compactSet = p.compactSet ∧ q.center = p.center ∧ q.slot = p.slot := by
  let u := S.source.chart p.center
  let c := M.charts.chart (D.atlas.anchor p.slot)
  let read : ℂ → M.Space := M.into ∘ f ∘ u.symm
  let action : FourSpace → FourSpace := fun y => c (H 1 (c.symm y))
  let F : ℂ → FourSpace := c ∘ H 1 ∘ read
  let O := p.parameterOpen ∩ (H 1 ∘ read) ⁻¹' c.source
  let J := u '' p.compactSet
  have hJ : IsCompact J := p.compact.image_of_continuousOn (u.continuousOn.mono p.in_source)
  have hread : ContinuousOn (H 1 ∘ read) p.parameterOpen :=
    ((H 1).continuous.comp (M.into.continuous.comp f.continuous)).comp_continuousOn
      (u.continuousOn_symm.mono p.in_target)
  have hO : IsOpen O := hread.isOpen_inter_preimage p.open_parameter c.open_source
  have hJO : J ⊆ O := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨p.parameter_cover ⟨a, ha, rfl⟩, ?_⟩
    change H 1 (M.into (f (u.symm (u a)))) ∈ c.source
    rw [u.left_inv (p.in_source ha)]
    exact hcap a ha
  have hF : ContDiffOn ℝ ∞ F O := by
    intro z hz
    have ho : read z ∈ c.source := p.image_in_chart z hz.1
    have hn : H 1 (read z) ∈ c.source := hz.2
    have hcoord : p.extension z = c (read z) := p.coordinates hz.1
    have hAt : ContDiffAt ℝ ∞ action (c (read z)) :=
      smooth_chart_slice M H hs 1 (D.atlas.anchor p.slot) (D.atlas.anchor p.slot)
        (read z) ho hn
    rw [← hcoord] at hAt
    apply ((hAt.comp z p.smooth_extension.contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [p.open_parameter.mem_nhds hz.1] with w hw
    have he : p.extension w = c (read w) := p.coordinates hw
    change c (H 1 (read w)) = c (H 1 (c.symm (p.extension w)))
    have how : read w ∈ c.source := p.image_in_chart w hw
    rw [he, c.left_inv how]
  obtain ⟨G, hG, hloc⟩ := extend_near_compact hJ hO hJO F hF
  let V := O ∩ interior {z | G z = F z}
  have hJV : J ⊆ V := fun z hz => ⟨hJO hz, mem_interior_iff_mem_nhds.mpr (hloc z hz)⟩
  have hsource' : p.compactSet ⊆ (S'.source.chart p.center).source := by
    simpa only [hSame] using p.in_source
  have htarget' : V ⊆ (S'.source.chart p.center).target := by
    rw [hSame]
    exact fun _ hz => p.in_target hz.1.1
  have hcover' : (S'.source.chart p.center) '' p.compactSet ⊆ V := by
    simpa only [hSame] using hJV
  refine ⟨{
    center := p.center
    compactSet := p.compactSet
    compact := p.compact
    in_source := hsource'
    slot := p.slot
    parameterOpen := V
    open_parameter := hO.inter isOpen_interior
    in_target := htarget'
    parameter_cover := hcover'
    image_in_chart := ?_
    extension := G
    smooth_extension := hG
    coordinates := ?_
  }, rfl, rfl, rfl⟩
  · intro z hz
    rw [hSame]
    change M.into (k (f (u.symm z))) ∈ c.source
    rw [hm]
    exact hz.1.2
  · intro z hz
    rw [hSame]
    change G z = c (M.into (k (f (u.symm z))))
    rw [hm]
    exact (show z ∈ {w | G w = F w} from interior_subset hz.2)

end Poincare4D.GPL.Global
