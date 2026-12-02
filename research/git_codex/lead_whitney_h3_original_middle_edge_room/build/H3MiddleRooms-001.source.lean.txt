import H3MiddleRoomsRaw

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.H3.OriginalSheetPair (NativeChart)

namespace Poincare4D.H3.OriginalMiddleEdge

theorem trim_inside {δ : ℝ} (hδ : 0 < δ) : trim δ ⊆ Ioo 0 1 := by
  intro t ht
  exact ⟨hδ.trans_le ht.1, ht.2.trans_lt (by linarith)⟩

theorem sheetRead_continuous {X : Type*} [TopologicalSpace X]
    (f : C(Sphere2, X)) (χ : NativeChart) : Continuous (sheetRead f χ) :=
  f.continuous.comp χ.inverse_smooth.continuous

theorem edgeTrace_compact {X : Type*} [TopologicalSpace X]
    (f : C(Sphere2, X)) (χ : NativeChart) {γ : ℝ → ℂ} (hγ : Continuous γ) (δ : ℝ) :
    IsCompact (edgeTrace f χ γ δ) :=
  isCompact_Icc.image ((sheetRead_continuous f χ).comp hγ)

theorem disk_radius {γ : ℝ → ℂ} (hγ : Continuous γ) (δ : ℝ) :
    ∃ r > 0, γ '' trim δ ⊆ ball (0 : ℂ) r := by
  obtain ⟨r, hr⟩ := (isCompact_Icc.image hγ).isBounded.subset_ball (0 : ℂ)
  exact ⟨max 1 r, zero_lt_one.trans_le (le_max_left _ _),
    hr.trans (ball_subset_ball (le_max_right _ _))⟩

theorem sheetFamily_closed {X : Type*} [TopologicalSpace X] [T2Space X]
    {ι : Type*} [Finite ι] (f : ι → C(Sphere2, X)) : IsClosed (sheetFamily f) :=
  isClosed_iUnion_of_finite fun i => (isCompact_range (f i).continuous).isClosed

private theorem disk_image_open (χ : NativeChart) (r : ℝ) :
    IsOpen (χ.e.symm '' ball (0 : ℂ) r) := by
  apply (χ.e.symm.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source ?_).mpr isOpen_ball
  change ball (0 : ℂ) r ⊆ χ.e.target
  rw [χ.target_eq]
  exact subset_univ _

/-- An initial open room can be shrunk by the literal compact forbidden
image of the full sheet outside of the chosen coordinate disk. -/
theorem sheetRoom_exists {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : C(Sphere2, X)) (χ : NativeChart) (hf : Injective f) {γ : ℝ → ℂ}
    {δ r : ℝ} (hr : 0 < r) (hγ : γ '' trim δ ⊆ ball (0 : ℂ) r)
    {O : Set X} (hO : IsOpen O) (hTrace : edgeTrace f χ γ δ ⊆ O) :
    ∃ V ⊆ O, SheetRoom f χ γ δ r V := by
  have hBad : IsCompact (outsideDisk f χ r) :=
    ((disk_image_open χ r).isClosed_compl.isCompact).image f.continuous
  let V := O ∩ (outsideDisk f χ r)ᶜ
  have hV : IsOpen V := hO.inter hBad.isClosed.isOpen_compl
  have hKV : edgeTrace f χ γ δ ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hTrace ⟨t, ht, rfl⟩, ?_⟩
    rintro ⟨x, hx, he⟩
    have hxy : x = χ.e.symm (γ t) := hf he
    exact hx ⟨γ t, hγ ⟨t, ht, rfl⟩, hxy.symm⟩
  have hOpen (z : X) (hz : z ∈ V) :
      z ∈ range f ↔ z ∈ sheetRead f χ '' ball (0 : ℂ) r := by
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x ∈ χ.e.symm '' ball (0 : ℂ) r := by
        by_contra hn
        exact hz.2 ⟨x, hn, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, _, rfl⟩
      exact ⟨χ.e.symm u, rfl⟩
  have hClosed (z : X) (hz : z ∈ V) :
      z ∈ range f ↔ z ∈ sheetRead f χ '' closedBall (0 : ℂ) r := by
    constructor
    · intro h
      exact image_mono ball_subset_closedBall ((hOpen z hz).mp h)
    · rintro ⟨u, _, rfl⟩
      exact ⟨χ.e.symm u, rfl⟩
  have hχ : Injective χ.e.symm := by
    intro u v h
    apply χ.e.toPartialEquiv.symm.injOn _ _ h <;>
      change _ ∈ χ.e.target <;> rw [χ.target_eq] <;> exact mem_univ _
  let d : closedBall (0 : ℂ) r → X := fun z => sheetRead f χ z.val
  have hd : IsClosedEmbedding d :=
    ((sheetRead_continuous f χ).comp continuous_subtype_val).isClosedEmbedding
      (hf.comp (hχ.comp Subtype.val_injective))
  exact ⟨V, inter_subset_left, ⟨hr, hγ, hV, hKV, hBad,
    Set.disjoint_left.mpr (fun _ hz hb => hz.2 hb), hOpen, hClosed, hd.restrictPreimage V⟩⟩

/-- The open rooms separate the two compact traces and avoid the specified
closed opposing images. Each entire sheet is captured by its own disk. -/
theorem separateSheetRooms {X : Type*} [TopologicalSpace X] [T2Space X]
    (d a : C(Sphere2, X)) (χd χa : NativeChart) (hd : Injective d) (ha : Injective a)
    {γd γa : ℝ → ℂ} (hγd : Continuous γd) (hγa : Continuous γa)
    (δ : ℝ) {rd ra : ℝ} (hrd : 0 < rd) (hra : 0 < ra)
    (hRd : γd '' trim δ ⊆ ball (0 : ℂ) rd)
    (hRa : γa '' trim δ ⊆ ball (0 : ℂ) ra)
    {D A : Set X} (hD : IsClosed D) (hA : IsClosed A)
    (hAd : range a ⊆ A)
    (hDA : Disjoint (edgeTrace d χd γd δ) A)
    (hAD : Disjoint (edgeTrace a χa γa δ) D) :
    ∃ U V : Set X, Disjoint U V ∧ Disjoint U A ∧ Disjoint V D ∧
      SheetRoom d χd γd δ rd U ∧ SheetRoom a χa γa δ ra V := by
  have hK := edgeTrace_compact d χd hγd δ
  have hL := edgeTrace_compact a χa hγa δ
  have hLA : edgeTrace a χa γa δ ⊆ A := by
    rintro _ ⟨t, _, rfl⟩
    exact hAd ⟨χa.e.symm (γa t), rfl⟩
  obtain ⟨U₀,V₀,hU₀,hV₀,hKU₀,hLV₀,hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact_isClosed hK hL hL.isClosed (hDA.mono_right hLA)
  obtain ⟨U, hU, u⟩ := sheetRoom_exists d χd hd hrd hRd
    (hU₀.inter hA.isOpen_compl) (fun _ hx => ⟨hKU₀ hx, Set.disjoint_left.mp hDA hx⟩)
  obtain ⟨V, hV, v⟩ := sheetRoom_exists a χa ha hra hRa
    (hV₀.inter hD.isOpen_compl) (fun _ hx => ⟨hLV₀ hx, Set.disjoint_left.mp hAD hx⟩)
  exact ⟨U,V,hUV.mono (hU.trans inter_subset_left) (hV.trans inter_subset_left),
    Set.disjoint_left.mpr (fun _ hx hy => (hU hx).2 hy),
    Set.disjoint_left.mpr (fun _ hx hy => (hV hx).2 hy),u,v⟩

end Poincare4D.H3.OriginalMiddleEdge
