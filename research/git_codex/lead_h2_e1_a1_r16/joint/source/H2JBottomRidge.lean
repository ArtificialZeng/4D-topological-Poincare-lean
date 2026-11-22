import H2JBottomField

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def pushedBottomRidge (O : AnchoredOutput seed) (i n : ℕ) : Set (W U) :=
  bottomSlice U (canonicalFit O i).b_pos (canonicalFit O i).b_le ''
    (bottom (U : Set P)) ⁻¹' frontier (O.ends.raw.tail n)

theorem pushedBottomRidge_compact (O : AnchoredOutput seed) (i n : ℕ) :
    IsCompact (pushedBottomRidge O i n) := by
  have hfront : IsCompact (frontier (O.ends.raw.tail n)) := by
    apply (tail_shell_compact O 0 n).of_isClosed_subset isClosed_frontier
    intro x hx
    exact ⟨by rw [O.ends.raw.zero]; trivial,hx.2⟩
  exact (seed.bottom_proper.isCompact_preimage hfront).image
    (bottomSlice_smooth (U := U) (canonicalFit O i).b_pos (canonicalFit O i).b_le).continuous

theorem pushedBottomRidge_nonempty (O : AnchoredOutput seed) (i : ℕ) {n : ℕ} (hn : 0 < n) :
    (pushedBottomRidge O i n).Nonempty := by
  obtain ⟨x,hx,hb⟩ := positive_frontier_meets_side O .bottom hn
  obtain ⟨p,rfl⟩ := (show x ∈ range (bottom (U : Set P)) from hb)
  exact ⟨_,p,hx,rfl⟩

private theorem localInward_area_open (f g : W U → ℝ) :
    IsOpen {x | LocalInwardFields f g {x}} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨A,hA,V,hV,hreads⟩ := hx x rfl
  refine Filter.mem_of_superset (interior_mem_nhds.2 hA) ?_
  intro y hy z hz
  have hz' : z = y := hz
  subst z
  exact ⟨A,mem_interior_iff_mem_nhds.1 hy,V,hV,hreads⟩

private theorem tailDepth_zero_iff (O : AnchoredOutput seed) (n : ℕ) (x : W U) :
    (a3TailDepth O n).value x = 0 ↔ x ∈ frontier (O.ends.raw.tail n) := by
  let D := a3TailDepth O n
  constructor
  · intro h
    exact ⟨subset_closure ((D.tail_iff x).2 h.ge),fun hx => by
      have hpos := (D.interior_iff x).1 hx
      linarith⟩
  · intro h
    exact le_antisymm (le_of_not_gt (fun hx => h.2 ((D.interior_iff x).2 hx)))
      ((D.tail_iff x).1 ((O.ends.raw.closed n).frontier_subset h))

/-- The actual glued bottom field. The patch size is bounded by the caller's
compact ambient clearance, and the zero pair in that patch is the whole ridge. -/
theorem actualBottomField (O : AnchoredOutput seed) (i n : ℕ) (hn : 0 < n)
    {C : Set (W U)} (hC : IsCompact C) (hR : pushedBottomRidge O i n ⊆ interior C) :
    let b := (canonicalFit O i).b
    let g := pushedInwardDepth O i .bottom
    ∃ (f : W U → ℝ) (V : NativeField U) (K R : Set (W U)),
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f ∧
      EqOn f ((a3TailDepth O n).value ∘ bottomPreimage b) (bottomReadBand b) ∧
      ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle nativeModel (W U))) ∧
      tsupport V ⊆ C ∧ IsCompact (tsupport V) ∧
      IsCompact K ∧ IsOpen R ∧ K ⊆ R ∧ R ⊆ interior C ∧
      pushedBottomRidge O i n ⊆ interior K ∧
      (∀ x, (f x,g x) = (0,0) ↔ x ∈ pushedBottomRidge O i n) ∧
      (∀ x ∈ R, V x ∈ inwardDirections f g x) := by
  let D := canonicalFit O i
  let b := D.b
  let g := pushedInwardDepth O i .bottom
  let r := pushedBottomRidge O i n
  let d := a3TailDepth O n
  obtain ⟨f,hfs,hread⟩ := smooth_bottom_read seed D.b_pos D.b_le d.smooth
  let G := {x : W U | LocalInwardFields f g {x}}
  have hGo : IsOpen G := localInward_area_open f g
  have hrG : r ⊆ G := by
    rintro x ⟨p,hp,rfl⟩
    have h0 := (tailDepth_zero_iff O n _).2 hp
    exact local_bottom_inward D.b_pos D.b_le hfs hread p (d.bottom_regular p h0)
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  have hrc := pushedBottomRidge_compact O i n
  obtain ⟨L,hLc,hrL,hLG⟩ := exists_compact_between hrc (hGo.inter isOpen_interior)
    (fun x hx => ⟨hrG hx,hR hx⟩)
  obtain ⟨K,hKc,hrK,hKL⟩ := exists_compact_between hrc isOpen_interior hrL
  have hloc : LocalInwardFields f g L := by
    intro x hx
    have h : LocalInwardFields f g {x} := (hLG hx).1
    exact h x rfl
  obtain ⟨V,hVs,hVC,hVcmp,hVread⟩ := inwardField_of_local seed hLc.isClosed isOpen_interior hC
    (hLG.trans inter_subset_right) interior_subset hloc
  refine ⟨f,V,K,interior L,hfs,hread,hVs,hVC,hVcmp,hKc,isOpen_interior,hKL,
    interior_subset.trans (hLG.trans inter_subset_right),hrK,?_,fun x hx => hVread x (interior_subset hx)⟩
  intro x
  constructor
  · intro hx
    have hxg : level U x = b/2 := sub_eq_zero.mp (congrArg Prod.snd hx)
    let p := x.val.1
    have he : bottomSlice U D.b_pos D.b_le p = x := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change level U (bottomSlice U D.b_pos D.b_le p) = level U x
      rw [bottomSlice_level,hxg]
    have hxB : bottomSlice U D.b_pos D.b_le p ∈ bottomReadBand (U := U) b := by
      change level U (bottomSlice U D.b_pos D.b_le p) ∈ Icc (b/2) (3*b/4)
      rw [bottomSlice_level]
      exact ⟨le_rfl,by linarith [D.b_pos]⟩
    have hf0 : f (bottomSlice U D.b_pos D.b_le p) = 0 := he.symm ▸ congrArg Prod.fst hx
    rw [hread hxB] at hf0
    change d.value (bottomPreimage b (bottomSlice U D.b_pos D.b_le p)) = 0 at hf0
    rw [bottomSlice_read D.b_pos D.b_le] at hf0
    exact ⟨p,(tailDepth_zero_iff O n _).1 hf0,he⟩
  · rintro ⟨p,hp,rfl⟩
    have hp0 := (tailDepth_zero_iff O n _).2 hp
    have hpB : bottomSlice U D.b_pos D.b_le p ∈ bottomReadBand (U := U) b := by
      change level U (bottomSlice U D.b_pos D.b_le p) ∈ Icc (b/2) (3*b/4)
      rw [bottomSlice_level]
      exact ⟨le_rfl,by linarith [D.b_pos]⟩
    apply Prod.ext
    · change f (bottomSlice U D.b_pos D.b_le p) = 0
      rw [hread hpB]
      change d.value (bottomPreimage b (bottomSlice U D.b_pos D.b_le p)) = 0
      rw [bottomSlice_read D.b_pos D.b_le]
      exact hp0
    · change level U (bottomSlice U D.b_pos D.b_le p) - b/2 = 0
      rw [bottomSlice_level,sub_self]

end Poincare4D.H2J
