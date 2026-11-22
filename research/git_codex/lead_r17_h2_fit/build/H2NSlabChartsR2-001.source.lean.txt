import H2NChartsR2
import H2KMarkAtlasResidual

/-! T3, slab part: the slab charts over base interiors, the chart-or-wall
dichotomy and the exact atlas reduction to the short-slab wall and rim
charts, on the parametric layout and on R2. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {O : AnchoredOutput seed}

theorem slabHeight_readOf (D : FitFamily O) (i : ℕ) (j : SlabRole)
    {p : P ⊕ U} (hp : p ∈ baseOf D i j) (a : WidthTwo) :
    slabHeight O i j ((boundaryCollar U).map (p,a)) = (a:ℝ)/(shortDepth O i:ℝ) := by
  rw [slabHeight,stripDepth_on (baseOf_side D i j hp)]

theorem mark_slab_chart_over_base_interiorOf (D : FitFamily O) (i : ℕ) (j : SlabRole)
    {T : Set (W U)} (x : T) {p : P ⊕ U} (hp : p ∈ interior (baseOf D i j)) {a : WidthTwo}
    (ha : a ≤ shortDepth O i) (hx : x.val = (boundaryCollar U).map (p,a))
    (hg : ∀ᶠ y in 𝓝 x.val, y ∈ T ↔ y ∈ (slabTriadOf D i j).carrier) : HasMarkChart x := by
  let K := boundaryCollar U
  let d := shortDepth O i
  let A := baseOf D i j
  have hf : ∀ s ∈ interior A, s ∈ A := fun _ hs => interior_subset hs
  by_cases ha' : a < d
  · let E := interior A ×ˢ Iio d
    have hD : IsOpen (K.map '' E) :=
      collar_open_image_shallow (isOpen_interior.prod isOpen_Iio)
        (fun q hq => (show (q.2:ℝ) < (d:ℝ) from hq.2).trans (mark_slab_depth_lt_two O i))
    have hIn : K.map '' E ⊆ (slabTriadOf D i j).carrier := by
      apply image_mono
      exact fun q hq => ⟨interior_subset hq.1,q.2.property.1,hq.2.le⟩
    have hmem : x.val ∈ K.map '' E := hx.symm ▸ mem_image_of_mem _ ⟨hp,ha'⟩
    refine ⟨∅,e1a_uncut_chart x (mem_interior_iff_mem_nhds.2 ?_) (notMem_empty _)⟩
    filter_upwards [hg,hD.mem_nhds hmem] with y hy h
    exact hy.2 (hIn h)
  · have hEq : a = d := ha.antisymm (le_of_not_gt ha')
    have ha0 : 0 < (a:ℝ) := by rw [hEq]; exact shortDepth_pos O i
    have ha2 : (a:ℝ) < 2 := by rw [hEq]; exact mark_slab_depth_lt_two O i
    let E := interior A ×ˢ {z : WidthTwo | (z:ℝ) < 2}
    have hD : IsOpen (K.map '' E) :=
      collar_open_image_shallow (isOpen_interior.prod (isOpen_Iio.preimage continuous_subtype_val))
        (fun q hq => hq.2)
    have hmem : x.val ∈ K.map '' E := hx.symm ▸ mem_image_of_mem _ ⟨hp,ha2⟩
    have hb : x.val ∉ cylinderBoundary U := by
      intro h
      have hz := (physicalDepth_zero_iff x.val).2 h
      rw [hx] at hz
      cases p
      · change ((a:ℝ)/8) * (1-(a:ℝ)/8) = 0 at hz
        exact (mul_pos (by linarith : 0 < (a:ℝ)/8) (by linarith : 0 < 1-(a:ℝ)/8)).ne' hz
      · change (1-(a:ℝ)/8) * (1-(1-(a:ℝ)/8)) = 0 at hz
        exact (mul_pos (by linarith : 0 < 1-(a:ℝ)/8) (by linarith : 0 < 1-(1-(a:ℝ)/8))).ne' hz
    refine ⟨∅,mark_indoor_scalar_chart x hb (fun y => 1-slabHeight O i j y)
      (.of_forall ((contMDiff_const (c := (1:ℝ))).sub (slabHeight_smooth O i j)))
      (mark_slab_height_rank O i j _) ?_⟩
    filter_upwards [hg,hD.mem_nhds hmem] with y hy hz
    obtain ⟨q,hq,rfl⟩ := hz
    rw [hy,slabHeight_readOf D i j (hf _ hq.1),sub_nonneg,
      div_le_iff₀ (show 0 < (d:ℝ) from shortDepth_pos O i),one_mul]
    change (K.map q ∈ K.map '' (A ×ˢ Icc collarZero d)) ↔ (q.2:ℝ) ≤ (d:ℝ)
    constructor
    · rintro ⟨z,hz,he⟩
      exact (K.embedding.injective he) ▸ hz.2.2
    · exact fun h => ⟨q,⟨hf _ hq.1,q.2.property.1,h⟩,rfl⟩

private theorem mark_slab_germOf (D : FitFamily O) (i : ℕ)
    {j k : SlabRole} (hjk : j ≠ k) {S : Set (W U)} (hS : IsCompact S)
    (hfree : S ⊆ freeBand O i) {x : W U} (hx : x ∈ (slabTriadOf D i j).carrier) :
    ∀ᶠ y in 𝓝 x, y ∈ S ∪ ((slabTriadOf D i j).carrier ∪ (slabTriadOf D i k).carrier) ↔
      y ∈ (slabTriadOf D i j).carrier := by
  have hs : x ∉ S := fun h => disjoint_left.1 (freeBand_off_slabOf D i j) (hfree h) hx
  have hk : x ∉ (slabTriadOf D i k).carrier :=
    fun h => disjoint_left.1 (slab_carriers_pairwiseOf D i hjk) hx h
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hs,
    (slabTriadOf D i k).compact.isClosed.isOpen_compl.mem_nhds hk] with y hyS hyK
  exact (or_iff_right hyS).trans (or_iff_left hyK)

/-- A point of the slab wall or of one of its two rims. -/
def MarkSlabWallPointOf (D : FitFamily O) (i : ℕ) (j : SlabRole) (x : W U) : Prop :=
  ∃ p ∈ frontier (baseOf D i j), ∃ a ∈ Icc collarZero (shortDepth O i),
    x = (boundaryCollar U).map (p,a)

private theorem mark_slab_chart_or_wallOf (D : FitFamily O) (i : ℕ) (j : SlabRole)
    {T : Set (W U)} (x : T) (hx : x.val ∈ (slabTriadOf D i j).carrier)
    (hg : ∀ᶠ y in 𝓝 x.val, y ∈ T ↔ y ∈ (slabTriadOf D i j).carrier) :
    HasMarkChart x ∨ MarkSlabWallPointOf D i j x.val := by
  obtain ⟨⟨p,a⟩,⟨hp,ha⟩,he⟩ := hx
  by_cases hp' : p ∈ interior (baseOf D i j)
  · exact Or.inl (mark_slab_chart_over_base_interiorOf D i j x hp' ha.2 he.symm hg)
  · exact Or.inr ⟨p,⟨subset_closure hp,hp'⟩,a,ha,he.symm⟩

theorem joint_y_chart_or_slab_wallOf (D : FitFamily O) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayoutOf D B X).Yplus i).carrier) :
    HasMarkChart x ∨ MarkSlabWallPointOf D i .yAway x.val ∨ MarkSlabWallPointOf D i .yToward x.val := by
  let S := (rawMotionAt O i).finish '' rawY O i
  have hS : IsCompact S := (rawY_compact O i).image (finish_continuous (rawMotionAt O i))
  have hSf : S ⊆ freeBand O i := by
    rintro y ⟨z,hz,rfl⟩
    exact (rawMotionAt O i).free 1 (smoothImage_free O i
      (forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le) hz)
  have hx := x.property
  change x.val ∈ S ∨ x.val ∈ (slabTriadOf D i .yAway).carrier ∨
    x.val ∈ (slabTriadOf D i .yToward).carrier at hx
  rcases hx with h | h | h
  · exact Or.inl (joint_y_chamber_chartOf D B X i x h)
  · obtain h₁ | h₂ := mark_slab_chart_or_wallOf D i .yAway x h
      (mark_slab_germOf D i (k := .yToward) (by decide) hS hSf h)
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
  · have hg : ∀ᶠ y in 𝓝 x.val, y ∈ ((jointLayoutOf D B X).Yplus i).carrier ↔
        y ∈ (slabTriadOf D i .yToward).carrier := by
      filter_upwards [mark_slab_germOf D i (k := .yAway) (by decide) hS hSf h] with y hy
      exact (or_congr Iff.rfl or_comm).trans hy
    obtain h₁ | h₂ := mark_slab_chart_or_wallOf D i .yToward x h hg
    · exact Or.inl h₁
    · exact Or.inr (Or.inr h₂)

theorem joint_q_chart_or_slab_wallOf (D : FitFamily O) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayoutOf D B X).Qplus i).carrier) :
    HasMarkChart x ∨ MarkSlabWallPointOf D i .qAway x.val ∨ MarkSlabWallPointOf D i .qToward x.val := by
  let S := (rawMotionAt O i).finish '' rawQ O i
  have hS : IsCompact S := (rawQ_compact O i).image (finish_continuous (rawMotionAt O i))
  have hSf : S ⊆ freeBand O i := by
    rintro y ⟨z,hz,rfl⟩
    exact (rawMotionAt O i).free 1 (smoothImage_free O i
      (forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le) hz)
  have hx := x.property
  change x.val ∈ S ∨ x.val ∈ (slabTriadOf D i .qAway).carrier ∨
    x.val ∈ (slabTriadOf D i .qToward).carrier at hx
  rcases hx with h | h | h
  · exact Or.inl (joint_q_chamber_chartOf D B X i x h)
  · obtain h₁ | h₂ := mark_slab_chart_or_wallOf D i .qAway x h
      (mark_slab_germOf D i (k := .qToward) (by decide) hS hSf h)
    · exact Or.inl h₁
    · exact Or.inr (Or.inl h₂)
  · have hg : ∀ᶠ y in 𝓝 x.val, y ∈ ((jointLayoutOf D B X).Qplus i).carrier ↔
        y ∈ (slabTriadOf D i .qToward).carrier := by
      filter_upwards [mark_slab_germOf D i (k := .qAway) (by decide) hS hSf h] with y hy
      exact (or_congr Iff.rfl or_comm).trans hy
    obtain h₁ | h₂ := mark_slab_chart_or_wallOf D i .qToward x h hg
    · exact Or.inl h₁
    · exact Or.inr (Or.inr h₂)

theorem joint_y_piece_of_slab_wall_chartsOf (D : FitFamily O) (B X : ℕ → RelTriad U) (i : ℕ)
    (hy : ∀ x : ((jointLayoutOf D B X).Yplus i).carrier,
      MarkSlabWallPointOf D i .yAway x.val ∨ MarkSlabWallPointOf D i .yToward x.val →
        HasMarkChart x) :
    Nonempty (CorneredPiece ((jointLayoutOf D B X).Yplus i).carrier) :=
  ⟨markCorneredPieceOfCharts (fun x => (joint_y_chart_or_slab_wallOf D B X i x).elim id (hy x))⟩

theorem joint_q_piece_of_slab_wall_chartsOf (D : FitFamily O) (B X : ℕ → RelTriad U) (i : ℕ)
    (hq : ∀ x : ((jointLayoutOf D B X).Qplus i).carrier,
      MarkSlabWallPointOf D i .qAway x.val ∨ MarkSlabWallPointOf D i .qToward x.val →
        HasMarkChart x) :
    Nonempty (CorneredPiece ((jointLayoutOf D B X).Qplus i).carrier) :=
  ⟨markCorneredPieceOfCharts (fun x => (joint_q_chart_or_slab_wallOf D B X i x).elim id (hq x))⟩

/-! R2 instances of the exact atlas reduction. -/

theorem joint_y_piece_of_slab_wall_chartsR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (hy : ∀ x : ((jointLayoutR2 O B X).Yplus i).carrier,
      MarkSlabWallPointOf (designedFitR2 O) i .yAway x.val ∨
        MarkSlabWallPointOf (designedFitR2 O) i .yToward x.val → HasMarkChart x) :
    Nonempty (CorneredPiece ((jointLayoutR2 O B X).Yplus i).carrier) :=
  joint_y_piece_of_slab_wall_chartsOf (designedFitR2 O) B X i hy

theorem joint_q_piece_of_slab_wall_chartsR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (hq : ∀ x : ((jointLayoutR2 O B X).Qplus i).carrier,
      MarkSlabWallPointOf (designedFitR2 O) i .qAway x.val ∨
        MarkSlabWallPointOf (designedFitR2 O) i .qToward x.val → HasMarkChart x) :
    Nonempty (CorneredPiece ((jointLayoutR2 O B X).Qplus i).carrier) :=
  joint_q_piece_of_slab_wall_chartsOf (designedFitR2 O) B X i hq

end Poincare4D.H2N
