import GPLRefreshPieces

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}

/-- Reuse the old prepared open set away from the actual compact support.
An incidence there retains its old native map on a source neighbourhood. -/
private theorem prepared_after_supported_move (P : Problem D S T)
    {k : X ≃ₜ X} {S' : ImmersedSurface M (moved k f)} (hSame : S'.source = S.source)
    (H : ℝ → M.Space ≃ₜ M.Space) {K : Set M.Space} (hK : IsCompact K)
    (hregion : K ⊆ P.region \ P.fixedSet)
    (hfix : ∀ y ∉ K, H 1 y = y ∧ (H 1).symm y = y)
    (hmark : ∀ y, M.into (k y) = H 1 (M.into y)) :
    ∃ U : Set M.Space, IsOpen U ∧ P.fixedSet ⊆ U ∧
      ∀ a b, M.into (moved k f a) ∈ U → moved k f a = g b → TransverseAt S' T a b := by
  let : T2Space M.Space := D.ambient_t2
  obtain ⟨U, hU, hfU, hprepared⟩ := P.prepared
  have hcompl : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  refine ⟨U ∩ Kᶜ, hU.inter hcompl, fun y hy => ⟨hfU hy, fun hk => (hregion hk).2 hy⟩, ?_⟩
  intro a b ha hab
  have hm : M.into (moved k f a) = H 1 (M.into (f a)) := hmark (f a)
  have hya : M.into (f a) = M.into (moved k f a) := by
    calc
      M.into (f a) = (H 1).symm (M.into (moved k f a)) := by rw [hm, Homeomorph.symm_apply_apply]
      _ = M.into (moved k f a) := (hfix _ ha.2).2
  have hfa : f a = moved k f a := M.embedding.injective hya
  have hOldU : M.into (f a) ∈ U := hya.symm ▸ ha.1
  have hOldK : M.into (f a) ∉ K := hya.symm ▸ ha.2
  have htr := hprepared a b hOldU (hfa.trans hab)
  have hloc : moved k f =ᶠ[nhds a] f := by
    have hnear := (hcompl.preimage (M.into.continuous.comp f.continuous)).mem_nhds hOldK
    filter_upwards [hnear] with a' ha'
    apply M.embedding.injective
    exact (hmark (f a')).trans (hfix _ ha').1
  let u := S.source.chart a
  have hu := S.source.mem_source a htr.first_regular
  have hT : Filter.Tendsto u.symm (nhds (u a)) (nhds a) := by
    have hc := u.symm.continuousAt (u.map_source hu)
    change Filter.Tendsto u.symm (nhds (u a)) (nhds (u.symm (u a))) at hc
    rwa [u.left_inv hu] at hc
  have hco : sheetCoordinates M S.source (moved k f) a (f a) =ᶠ[nhds (u a)]
      sheetCoordinates M S.source f a (f a) := by
    filter_upwards [hloc.comp_tendsto hT] with z hz
    change (M.charts.chart (M.into (f a))) (M.into (moved k f (u.symm z))) =
      (M.charts.chart (M.into (f a))) (M.into (f (u.symm z)))
    change moved k f (u.symm z) = f (u.symm z) at hz
    rw [hz]
  refine ⟨by rw [hSame]; exact htr.first_regular, htr.second_regular, hab, ?_⟩
  have hold := htr.determinant_ne
  unfold intersectionDerivative at hold ⊢
  rw [hSame, ← hfa, hco.fderiv_eq]
  exact hold

/-- Exact refresh of the original Problem after the marked supported family. -/
theorem supportedProblemRefresh_holds (P : Problem D S T) {k : X ≃ₜ X}
    (S' : ImmersedSurface M (moved k f)) (H : ℝ → M.Space ≃ₜ M.Space)
    (K : Set M.Space) (δ : ℝ) :
    supportedProblemRefreshTarget P S' H K δ := by
  intro hSame hK hregion hfix hmark hsmooth hmargin hsmall
  have hpost (i : Fin P.first.count) (a : A) (ha : a ∈ (P.first.piece i).compactSet) :
      H 1 (M.into (f a)) ∈ (M.charts.chart (D.atlas.anchor (P.first.piece i).slot)).source :=
    hmargin i a ha _ ((hsmall _).trans_le (min_le_left _ _))
  choose piece hcompact hcenter hslot using
    fun i => refresh_firstPiece (P.first.piece i) hSame H hsmooth hmark (hpost i)
  let first : Window D S' := {
    window := P.first.window
    compact := P.first.compact
    regular := by rw [hSame]; exact P.first.regular
    count := P.first.count
    piece := piece
    cover := by
      intro a ha
      obtain ⟨i, hi⟩ := mem_iUnion.mp (P.first.cover ha)
      exact mem_iUnion.mpr ⟨i, by simpa only [hcompact i] using hi⟩
  }
  have hmovable (a : A) : M.into (moved k f a) ∈ P.fixedSet ∪ P.region := by
    change M.into (k (f a)) ∈ _
    rw [hmark]
    by_cases ha : M.into (f a) ∈ K
    · have hHa := (invariant_of_fixed_compl (H 1) (Subset.rfl : K ⊆ K)
        (fun y hy => (hfix y hy).1) (M.into (f a))).mp ha
      exact Or.inr (hregion hHa).1
    · rw [(hfix _ ha).1]
      exact P.movable a
  have hsep (a : A) (b : B) (hab : a ∉ first.window ∨ b ∉ P.second.window) :
      P.buffer / 2 ≤ D.metric.dist (M.into (moved k f a)) (M.into (g b)) := by
    let : MetricSpace M.Space := D.metric
    let o := M.into (f a)
    let n := H 1 o
    let y := M.into (g b)
    have h0 : P.buffer ≤ dist o y := P.separated a b hab
    have h1 : dist n o < P.buffer / 2 := (hsmall o).trans_le (min_le_right _ _)
    have h2 : dist o y ≤ dist n o + dist n y := by
      have h := dist_triangle o n y
      rwa [dist_comm o n] at h
    change P.buffer / 2 ≤ dist (M.into (k (f a))) y
    rw [hmark]
    change P.buffer / 2 ≤ dist n y
    linarith
  let next : Problem D S' T := {
    first := first
    second := P.second
    normal := P.normal
    fixedSet := P.fixedSet
    closed_fixedSet := P.closed_fixedSet
    region := P.region
    open_region := P.open_region
    region_regular := P.region_regular
    region_in_range := P.region_in_range
    movable := hmovable
    buffer := P.buffer / 2
    buffer_pos := half_pos P.buffer_pos
    separated := hsep
    prepared := prepared_after_supported_move P hSame H hK hregion hfix hmark
  }
  refine ⟨⟨next, hSame, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩⟩
  intro i
  exact ⟨hcompact i, hcenter i, hslot i⟩

/-- Refresh using the literal time-one ambient map, lift and immersion already
constructed by the supported common-chart move. -/
theorem OneCommonMove.refresh {P : Problem D S T} {x : M.Space} {C : CommonCapture P x}
    {α : ℝ} (W : OneCommonMove C α) (hmargin : FirstChartMargin P α) :
    Nonempty (RefreshedProblem P W.immersion) := by
  apply supportedProblemRefresh_holds P W.immersion W.pasted.H (C.moveSupport W.r) α
    W.same_source W.pasted.compact (fun _ hy => (W.support_region hy).1)
    (W.pasted.fixed 1) (W.marking 1) W.pasted.smooth hmargin
  intro y
  have h := (W.small 1 y).1.trans_le (min_le_right _ _)
  exact lt_min (h.trans_le (min_le_right _ _)) (h.trans_le (min_le_left _ _))

/-- A selectable actual supported move whose output is admissible for the next
step, with the local native transversality carried by this very move. -/
theorem nativeProblemRefresh_holds (P : Problem D S T) (x : M.Space) (ε : ℝ) :
    nativeProblemRefreshTarget P x ε := by
  intro hx ha hb hε
  obtain ⟨δ, hδ, hm⟩ := firstChartMargin_holds P
  let α := min ε δ
  have hα : 0 < α := lt_min hε hδ
  have hmargin : FirstChartMargin P α := fun i a ha' y hy =>
    hm i a ha' y (hy.trans_le (min_le_right _ _))
  obtain ⟨C, W, htr⟩ := oneCommonNative_holds P x α hx ha hb hα
  exact ⟨α, hα, min_le_left _ _, hmargin, C, W, W.refresh hmargin, htr⟩

end Poincare4D.GPL.Global
