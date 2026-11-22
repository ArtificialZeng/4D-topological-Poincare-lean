import H2NA2R2
import H2KMarkChamberCharts

/-! T3, chamber part: the accepted chamber and ridge charts on the
parametric layout, hence on R2.  Off the slabs the carriers of any two fit
families agree pointwise on the free band (`yOf_iff_on_free`), so the
accepted reads transfer; the chart constructors are generic in the set. -/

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

theorem yOf_iff_on_free (D D' : FitFamily O) (B X : ℕ → RelTriad U) (i : ℕ) {y : W U}
    (hy : y ∈ freeBand O i) :
    y ∈ ((jointLayoutOf D B X).Yplus i).carrier ↔ y ∈ ((jointLayoutOf D' B X).Yplus i).carrier := by
  have h1 := disjoint_left.1 (freeBand_off_slabsOf D i) hy
  have h2 := disjoint_left.1 (freeBand_off_slabsOf D' i) hy
  change y ∈ (markImage (rawMotionAt O i) (ySpec O i).rawMarking).carrier ∪ (YslabsOf D i).carrier ↔
    y ∈ (markImage (rawMotionAt O i) (ySpec O i).rawMarking).carrier ∪ (YslabsOf D' i).carrier
  rw [mem_union,mem_union,or_iff_left (fun h => h1 (Or.inl h)),or_iff_left (fun h => h2 (Or.inl h))]

theorem qOf_iff_on_free (D D' : FitFamily O) (B X : ℕ → RelTriad U) (i : ℕ) {y : W U}
    (hy : y ∈ freeBand O i) :
    y ∈ ((jointLayoutOf D B X).Qplus i).carrier ↔ y ∈ ((jointLayoutOf D' B X).Qplus i).carrier := by
  have h1 := disjoint_left.1 (freeBand_off_slabsOf D i) hy
  have h2 := disjoint_left.1 (freeBand_off_slabsOf D' i) hy
  change y ∈ (markImage (rawMotionAt O i) (qSpec O i).rawMarking).carrier ∪ (QslabsOf D i).carrier ↔
    y ∈ (markImage (rawMotionAt O i) (qSpec O i).rawMarking).carrier ∪ (QslabsOf D' i).carrier
  rw [mem_union,mem_union,or_iff_left (fun h => h1 (Or.inr h)),or_iff_left (fun h => h2 (Or.inr h))]

theorem region_free (i : ℕ) (j : Bool × CutRole) (hn : 0 < cutIndex O i j.2) {x : W U}
    (hx : x ∈ (chosenBox O i j hn).localBox.region) : x ∈ freeBand O i :=
  (germRegion_clear O i j ((chosenClearance_spec O i j).2.2 ((chosenBox O i j hn).source_within hx))).1

theorem joint_ridge_modelsOf (D : FitFamily O) (B X : ℕ → RelTriad U)
    (i : ℕ) (j : Bool × CutRole) (hn : 0 < cutIndex O i j.2) :
    let J := chosenBox O i j hn
    let d := fun x => (J.depths.cut x,ridgeDepth O i j.1 x)
    ∀ x ∈ J.localBox.region,
      (x ∈ ((jointLayoutOf D B X).Yplus i).carrier ↔
        d x ∈ markYModel J.radius_pos (sameMark O i j) j.2) ∧
      (x ∈ ((jointLayoutOf D B X).Qplus i).carrier ↔
        d x ∈ markQModel J.radius_pos (sameMark O i j) j.2) := by
  dsimp only
  intro x hx
  have h := joint_ridge_models O B X i j hn x hx
  rw [← jointLayoutOf_designedFit] at h
  have hf := region_free i j hn hx
  exact ⟨(yOf_iff_on_free D (designedFit O) B X i hf).trans h.1,
    (qOf_iff_on_free D (designedFit O) B X i hf).trans h.2⟩

private theorem planar_chart_of_submersion {S : Set (W U)} (x : S)
    (hb : x.val ∉ cylinderBoundary U) (d : W U → MarkPlane)
    (hd : ContMDiff nativeModel 𝓘(ℝ,MarkPlane) ∞ d)
    (hr : Surjective (mfderiv nativeModel 𝓘(ℝ,MarkPlane) d x.val))
    {T : Set MarkPlane} (hs : ∀ᶠ y in 𝓝 x.val, y ∈ S ↔ d y ∈ T)
    (hT : Nonempty (MarkPlanarFace T (d x.val)) ∨ Nonempty (MarkPlanarPair T (d x.val))) :
    HasMarkChart x := by
  rcases hT with h | h
  · obtain ⟨D⟩ := h
    refine ⟨∅,mark_indoor_scalar_chart x hb (D.depth ∘ d) ?_ ?_ ?_⟩
    · exact (hd.continuous.continuousAt.eventually D.smooth).mono
        (fun y h => h.contMDiffAt.comp y (hd y))
    · change Surjective (mvfderiv nativeModel (D.depth ∘ d) x.val)
      have hD := (D.smooth.self_of_nhds.differentiableAt (by simp)).mdifferentiableAt
      rw [mvfderiv_comp x.val hD ((hd x.val).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
      exact D.rank.comp hr
    · exact (hs.and (hd.continuous.continuousAt.eventually D.read)).mono (fun _ h => h.1.trans h.2)
  · obtain ⟨D⟩ := h
    refine ⟨{y | (D.depth (d y)).1 = 0 ∧ (D.depth (d y)).2 = 0},
      mark_indoor_pair_chart x hb (D.depth ∘ d) ?_ ?_ ?_ Iff.rfl⟩
    · exact (hd.continuous.continuousAt.eventually D.smooth).mono
        (fun y h => h.contMDiffAt.comp y (hd y))
    · change Surjective (mvfderiv nativeModel (D.depth ∘ d) x.val)
      have hD := (D.smooth.self_of_nhds.differentiableAt (by simp)).mdifferentiableAt
      rw [mvfderiv_comp x.val hD ((hd x.val).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
      exact D.rank.comp hr
    · exact (hs.and (hd.continuous.continuousAt.eventually D.read)).mono (fun _ h => h.1.trans h.2)

private theorem y_model_regular {r : ℝ} (hr : 0 < r) (s : Bool) (j : CutRole)
    {p : MarkPlane} (hp : p ∈ markYModel hr s j) :
    Nonempty (MarkPlanarFace (markYModel hr s j) p) ∨
      Nonempty (MarkPlanarPair (markYModel hr s j) p) := by
  cases j <;> cases s
  · exact Or.inr (markBevel_regular hr true hp)
  · exact Or.inl ⟨markChamfer_regular hr true p⟩
  · exact Or.inr (markBevel_regular hr false hp)
  · exact Or.inl (markSlit_regular hr false hp)
  · exact hp.elim
  · exact hp.elim

private theorem q_model_regular {r : ℝ} (hr : 0 < r) (s : Bool) (j : CutRole)
    {p : MarkPlane} (hp : p ∈ markQModel hr s j) :
    Nonempty (MarkPlanarFace (markQModel hr s j) p) ∨
      Nonempty (MarkPlanarPair (markQModel hr s j) p) := by
  cases j <;> cases s
  · exact hp.elim
  · exact hp.elim
  · exact Or.inr (markBevel_regular hr true hp)
  · exact Or.inl (markSlit_regular hr true hp)
  · exact Or.inr (markBevel_regular hr false hp)
  · exact Or.inl ⟨markChamfer_regular hr false p⟩

theorem joint_ridge_chartsOf (D : FitFamily O) (B X : ℕ → RelTriad U)
    (i : ℕ) (j : Bool × CutRole) (hn : 0 < cutIndex O i j.2) :
    let J := chosenBox O i j hn
    (∀ x : ((jointLayoutOf D B X).Yplus i).carrier, x.val ∈ J.localBox.region → HasMarkChart x) ∧
    (∀ x : ((jointLayoutOf D B X).Qplus i).carrier, x.val ∈ J.localBox.region → HasMarkChart x) := by
  dsimp only
  let J := chosenBox O i j hn
  let d := fun x : W U => (J.depths.cut x,ridgeDepth O i j.1 x)
  have hd : ContMDiff nativeModel 𝓘(ℝ,MarkPlane) ∞ d := by
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact J.depths.smooth.prodMk (ridgeDepth_smooth O i j.1)
  have hB {x : W U} (hx : x ∈ J.localBox.region) : x ∉ cylinderBoundary U :=
    mark_free_off_physical O i (region_free i j hn hx)
  have hR {x : W U} (hx : x ∈ J.localBox.region) :
      Surjective (mfderiv nativeModel 𝓘(ℝ,MarkPlane) d x) := by
    rw [modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact joint_ridge_rank O i j hn x hx
  constructor
  · intro x hx
    have h := (joint_ridge_modelsOf D B X i j hn x.val hx).1.1 x.property
    apply planar_chart_of_submersion x (hB hx) d hd (hR hx) _ (y_model_regular _ _ _ h)
    filter_upwards [J.localBox.region_open.mem_nhds hx] with y hy
    exact (joint_ridge_modelsOf D B X i j hn y hy).1
  · intro x hx
    have h := (joint_ridge_modelsOf D B X i j hn x.val hx).2.1 x.property
    apply planar_chart_of_submersion x (hB hx) d hd (hR hx) _ (q_model_regular _ _ _ h)
    filter_upwards [J.localBox.region_open.mem_nhds hx] with y hy
    exact (joint_ridge_modelsOf D B X i j hn y hy).2

/-- Both actual index-zero Q⁺ bevel vertices have smooth quadrant charts. -/
theorem joint_zero_q_bevel_chartsOf (D : FitFamily O) (B X : ℕ → RelTriad U) :
    let j : Bool × CutRole := (false,.middle)
    let J := chosenBox O 0 j (joint_zero_middle_positive O)
    ∀ p ∈ ({(0,J.radius),(J.radius,0)} : Set MarkPlane),
      ∃ x : ((jointLayoutOf D B X).Qplus 0).carrier,
        (J.depths.cut x.val,ridgeDepth O 0 j.1 x.val) = p ∧ HasMarkChart x := by
  dsimp only
  intro p hp
  obtain ⟨x,hx,hQ,hp'⟩ := joint_zero_q_bevel_vertices O B X p hp
  rw [← jointLayoutOf_designedFit] at hQ
  have hQ' := (qOf_iff_on_free D (designedFit O) B X 0 (region_free 0 _ _ hx)).2 hQ
  exact ⟨⟨x,hQ'⟩,hp',(joint_ridge_chartsOf D B X 0 (false,.middle) (joint_zero_middle_positive O)).2
    ⟨x,hQ'⟩ hx⟩

private theorem mark_chamber_eventual (i : ℕ) {S A : Set (W U)}
    (hA : Disjoint (freeBand O i) A) {x : W U} (hfree : x ∈ freeBand O i)
    (hbox : ∀ j : Bool × CutRole, ∀ hn : 0 < cutIndex O i j.2,
      x ∉ (chosenBox O i j hn).localBox.region) :
    ∀ᶠ y in 𝓝 x, y ∈ ((rawMotionAt O i).finish '' S ∪ A) ↔ y ∈ S := by
  have hnos : x ∉ markSupport O i := fun h => by
    obtain ⟨j,hn,hx⟩ := markSupport_boxes O i h
    exact hbox j hn hx
  filter_upwards [(freeBand_open O i).mem_nhds hfree,markMotion_image_germ O i S hnos] with y hy hread
  exact (or_iff_left (fun h => disjoint_left.1 hA hy h)).trans hread

theorem joint_y_chamber_chartOf (D : FitFamily O) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayoutOf D B X).Yplus i).carrier)
    (hx : x.val ∈ (rawMotionAt O i).finish '' rawY O i) :
    HasMarkChart x := by
  by_cases hh : ∃ j : Bool × CutRole, ∃ hn : 0 < cutIndex O i j.2,
      x.val ∈ (chosenBox O i j hn).localBox.region
  · obtain ⟨j,hn,hm⟩ := hh
    exact (joint_ridge_chartsOf D B X i j hn).1 x hm
  have hbox j hn (h : x.val ∈ (chosenBox O i j hn).localBox.region) : False := hh ⟨j,hn,h⟩
  have hn := ((canonical_selection O).1.2.2.1 i)
  have hS := forward_Y_in_whole i hn.2.1.le
  have hfree : x.val ∈ freeBand O i := by
    obtain ⟨y,hy,he⟩ := hx
    rw [← he]
    exact (rawMotionAt O i).free 1 (smoothImage_free O i hS hy)
  apply mark_raw_chamber_chart_off_boxes O i .first .middle hn.1 hS x _ hbox
  exact mark_chamber_eventual i (S := rawY O i)
    ((freeBand_off_slabsOf D i).mono_right subset_union_left) hfree hbox

theorem joint_q_chamber_chartOf (D : FitFamily O) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayoutOf D B X).Qplus i).carrier)
    (hx : x.val ∈ (rawMotionAt O i).finish '' rawQ O i) :
    HasMarkChart x := by
  by_cases hh : ∃ j : Bool × CutRole, ∃ hn : 0 < cutIndex O i j.2,
      x.val ∈ (chosenBox O i j hn).localBox.region
  · obtain ⟨j,hn,hm⟩ := hh
    exact (joint_ridge_chartsOf D B X i j hn).2 x hm
  have hbox j hn (h : x.val ∈ (chosenBox O i j hn).localBox.region) : False := hh ⟨j,hn,h⟩
  have hn := ((canonical_selection O).1.2.2.1 i)
  have hS := forward_Q_in_whole i hn.1.le
  have hfree : x.val ∈ freeBand O i := by
    obtain ⟨y,hy,he⟩ := hx
    rw [← he]
    exact (rawMotionAt O i).free 1 (smoothImage_free O i hS hy)
  apply mark_raw_chamber_chart_off_boxes O i .middle .finish hn.2.1 hS x _ hbox
  exact mark_chamber_eventual i (S := rawQ O i)
    ((freeBand_off_slabsOf D i).mono_right subset_union_right) hfree hbox

/-! R2 instances. `joint_chambers_nonempty` (accepted) does not mention the
layout and inhabits these chamber parts at every index. -/

theorem joint_y_chamber_chartR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayoutR2 O B X).Yplus i).carrier)
    (hx : x.val ∈ (rawMotionAt O i).finish '' rawY O i) : HasMarkChart x :=
  joint_y_chamber_chartOf (designedFitR2 O) B X i x hx

theorem joint_q_chamber_chartR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (x : ((jointLayoutR2 O B X).Qplus i).carrier)
    (hx : x.val ∈ (rawMotionAt O i).finish '' rawQ O i) : HasMarkChart x :=
  joint_q_chamber_chartOf (designedFitR2 O) B X i x hx

theorem joint_zero_q_bevel_chartsR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    let j : Bool × CutRole := (false,.middle)
    let J := chosenBox O 0 j (joint_zero_middle_positive O)
    ∀ p ∈ ({(0,J.radius),(J.radius,0)} : Set MarkPlane),
      ∃ x : ((jointLayoutR2 O B X).Qplus 0).carrier,
        (J.depths.cut x.val,ridgeDepth O 0 j.1 x.val) = p ∧ HasMarkChart x :=
  joint_zero_q_bevel_chartsOf (designedFitR2 O) B X

end Poincare4D.H2N
