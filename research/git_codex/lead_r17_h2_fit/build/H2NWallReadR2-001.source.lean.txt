import H2NSlabChartsR2
import H2KMarkWallResidents
import H2KMarkSlabBaseGerms

/-! T3, walls: residents of the wall residual, the regular base germ and the
product read of the slab wall in the fixed collar.  On R2 the product read
is unconditional for all four roles and every index; at index zero the
`yAway` wall is inhabited (`joint_slab_wall_residentR2_zero_away`), so the
read is not vacuous there. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K
open Poincare4D.H2K.CoordinateFootprint

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {O : AnchoredOutput seed}

theorem wall_midpointOf (D : FitFamily O) (i : ℕ) (j : SlabRole)
    (h : (frontier (baseOf D i j)).Nonempty) :
    ∃ x ∈ (slabTriadOf D i j).carrier,
      MarkSlabWallPointOf D i j x ∧ slabHeight O i j x = 1/2 := by
  obtain ⟨p,hp⟩ := h
  let d := shortDepth O i
  have hd : 0 < (d:ℝ) := shortDepth_pos O i
  have hd' : (d:ℝ) < 2 := mark_slab_depth_lt_two O i
  let a : WidthTwo := ⟨(d:ℝ)/2,by constructor <;> linarith⟩
  have ha : a ∈ Icc collarZero d := ⟨a.property.1,(half_lt_self hd).le⟩
  have hb := (baseOf_compact D i j).isClosed.frontier_subset hp
  let x := (boundaryCollar U).map (p,a)
  refine ⟨x,mem_image_of_mem _ ⟨hb,ha⟩,⟨p,hp,a,ha,rfl⟩,?_⟩
  rw [slabHeight_readOf D i j hb]
  change (d:ℝ)/2/(d:ℝ) = 1/2
  field_simp

theorem joint_slab_wall_residentsOf (D : FitFamily O) (B X : ℕ → RelTriad U) (i : ℕ) :
    (∃ x : ((jointLayoutOf D B X).Yplus i).carrier,
      MarkSlabWallPointOf D i .yToward x.val ∧ slabHeight O i .yToward x.val = 1/2) ∧
    (∃ x : ((jointLayoutOf D B X).Qplus i).carrier,
      MarkSlabWallPointOf D i .qAway x.val ∧ slabHeight O i .qAway x.val = 1/2) := by
  let F := D i
  have hm := Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 i).1
  obtain ⟨x,hx,hw,hh⟩ := wall_midpointOf D i .yToward
    (upperPatch_frontier F.toFittedPatches hm F.yToward_compact F.yToward_interior F.yToward_side
      (fun _ h => Or.inl (Or.inl h)))
  obtain ⟨y,hy,hw',hh'⟩ := wall_midpointOf D i .qAway
    (upperPatch_frontier F.toFittedPatches hm F.qAway_compact F.qAway_interior F.qAway_side
      (fun _ h => Or.inl (Or.inr h)))
  exact ⟨⟨⟨x,Or.inr (Or.inr hx)⟩,hw,hh⟩,⟨⟨y,Or.inr (Or.inl hy)⟩,hw',hh'⟩⟩

/-- The index-zero away base of ANY fit has a nonempty frontier: a lower-end
point with foot in the open Q shell is never in it. -/
theorem away_zero_frontier (F : SharpFittedPatches (canonicalWindows O) 0) :
    (frontier F.yAway).Nonempty := by
  let w := canonicalWindows O
  have hmf := ((canonical_selection O).1.2.2.1 0).2.1
  obtain ⟨x,hxs,hx⟩ := side_meets_open_shell O (lowerSide w 0) hmf
  rw [← foot_image_endBases (U := U)] at hxs
  obtain ⟨p,hps,rfl⟩ := hxs
  have hf : w.first 0 = 0 := first_zero_of_e1R2 (canonical_selection O)
  have hpb : p ∉ F.yAway := by
    intro h
    rcases F.lower_clear p h with h' | h'
    · exact h'.2 (interior_subset hx.1)
    · apply h'
      rw [hf]
      change foot U p ∈ O.ends.raw.tail 0
      rw [O.ends.raw.zero]
      trivial
  have hpconn := endBases_preconnected seed (lowerSide w 0)
  by_contra hF
  have hcover : endBases U (lowerSide w 0) ⊆ interior F.yAway ∪ F.yAwayᶜ := by
    intro y _
    by_cases hyB : y ∈ F.yAway
    · left
      by_contra hyI
      exact hF ⟨y,subset_closure hyB,hyI⟩
    · exact Or.inr hyB
  obtain ⟨z,hz,_⟩ := F.yAway_resident
  obtain ⟨y,_,hyi,hyo⟩ := hpconn _ _ isOpen_interior F.yAway_compact.isClosed.isOpen_compl hcover
    ⟨z,F.yAway_side (interior_subset hz),hz⟩ ⟨p,hps,hpb⟩
  exact hyo (interior_subset hyi)

/-- Non-vacuity of the index-zero `yAway` wall on R2: an actual point of the
R2 Y⁺ carrier on that wall, at half height. -/
theorem joint_slab_wall_residentR2_zero_away (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ∃ x : ((jointLayoutR2 O B X).Yplus 0).carrier,
      MarkSlabWallPointOf (designedFitR2 O) 0 .yAway x.val ∧
        slabHeight O 0 .yAway x.val = 1/2 := by
  obtain ⟨x,hx,hw,hh⟩ := wall_midpointOf (designedFitR2 O) 0 .yAway
    (away_zero_frontier (designedFitR2 O 0))
  exact ⟨⟨x,Or.inr (Or.inl hx)⟩,hw,hh⟩

private theorem ball_on_union_frontier (A E : H2L.CoordinateFootprint (P ⊕ U))
    (hd : Disjoint A.carrier E.carrier) {p : P ⊕ U}
    (hp : p ∈ frontier (A.carrier ∪ E.carrier)) :
    ∃ B : H2L.CoordinateFootprint (P ⊕ U), p ∈ frontier B.carrier ∧
      ∀ᶠ q in 𝓝 p, q ∈ A.carrier ∪ E.carrier ↔ q ∈ B.carrier := by
  have hp' : p ∈ A.carrier ∪ E.carrier :=
    (A.compact.isClosed.union E.compact.isClosed).frontier_subset hp
  rcases hp' with ha | he
  · refine ⟨A,⟨subset_closure ha,fun h => hp.2 (interior_mono subset_union_left h)⟩,?_⟩
    have hn : p ∉ E.carrier := fun h => disjoint_left.1 hd ha h
    filter_upwards [E.compact.isClosed.isOpen_compl.mem_nhds hn] with _ h
    exact or_iff_left h
  · refine ⟨E,⟨subset_closure he,fun h => hp.2 (interior_mono subset_union_right h)⟩,?_⟩
    have hn : p ∉ A.carrier := fun h => disjoint_left.1 hd h he
    filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds hn] with _ h
    exact or_iff_right h

theorem joint_base_ball_germOf (D : FitFamily O) (i : ℕ) (j : SlabRole)
    (h0 : j = .yAway → i = 0 → (D i).bottomExtra = none)
    {p : P ⊕ U} (hp : p ∈ frontier (baseOf D i j)) :
    ∃ B : H2L.CoordinateFootprint (P ⊕ U), p ∈ frontier B.carrier ∧
      ∀ᶠ q in 𝓝 p, q ∈ baseOf D i j ↔ q ∈ B.carrier := by
  let F := D i
  cases j
  · have hB : baseOf D i .yAway = F.bottomResident.carrier ∪
        (F.bottomExtra.elim ∅ H2L.CoordinateFootprint.carrier) := F.bottom_eq
    by_cases hi : i = 0
    · rw [h0 rfl hi] at hB
      simp only [Option.elim,union_empty] at hB
      exact ⟨F.bottomResident,hB ▸ hp,.of_forall fun _ => by rw [hB]⟩
    · obtain ⟨E,he,hd⟩ := fit_positive_away_clearance O F
        (joint_first_pos_of_index_pos O (Nat.pos_of_ne_zero hi))
      rw [he] at hB
      obtain ⟨B,hBf,hbg⟩ := ball_on_union_frontier F.bottomResident E hd (hB ▸ hp)
      exact ⟨B,hBf,hB.symm ▸ hbg⟩
  · have hB : baseOf D i .yToward = F.upperY.carrier := F.yt_eq
    exact ⟨F.upperY,hB ▸ hp,.of_forall fun _ => by rw [hB]⟩
  · have hB : baseOf D i .qAway = F.upperQAway.carrier := F.qa_eq
    exact ⟨F.upperQAway,hB ▸ hp,.of_forall fun _ => by rw [hB]⟩
  · have hB : baseOf D i .qToward = F.upperQToward.carrier := F.qt_eq
    exact ⟨F.upperQToward,hB ▸ hp,.of_forall fun _ => by rw [hB]⟩

theorem joint_slab_base_regular_germOf (D : FitFamily O) (i : ℕ) (j : SlabRole)
    (h0 : j = .yAway → i = 0 → (D i).bottomExtra = none)
    {p : P ⊕ U} (hp : p ∈ frontier (baseOf D i j)) :
    ∃ f : P ⊕ U → ℝ, f p = 0 ∧ mvfderiv 𝓘(ℝ,Euclidean4) f p ≠ 0 ∧
      (∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ f q) ∧
      ∀ᶠ q in 𝓝 p, q ∈ baseOf D i j ↔ 0 ≤ f q := by
  obtain ⟨B,hB,hg⟩ := joint_base_ball_germOf D i j h0 hp
  have hs := mark_footprint_source B (B.compact.isClosed.frontier_subset hB)
  let N := (chartAt Euclidean4 B.centre).source
  have hN : IsOpen N := (chartAt Euclidean4 B.centre).open_source
  refine ⟨markFootprintDepth B,markFootprintDepth_zero B hB,markFootprintDepth_regular B hB,?_,?_⟩
  · filter_upwards [hN.mem_nhds hs] with _ hu using
      (markFootprintDepth_smooth B).contMDiffAt (hN.mem_nhds hu)
  · filter_upwards [hN.mem_nhds hs,hg] with _ hu hr using hr.trans (markFootprintDepth_read B hu)

theorem joint_slab_wall_product_readOf (D : FitFamily O) (i : ℕ) (j : SlabRole)
    (h0 : j = .yAway → i = 0 → (D i).bottomExtra = none)
    {p : P ⊕ U} (hp : p ∈ frontier (baseOf D i j)) (a : WidthTwo) :
    ∃ f : P ⊕ U → ℝ, f p = 0 ∧ mvfderiv 𝓘(ℝ,Euclidean4) f p ≠ 0 ∧
      (∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ f q) ∧
      ∀ᶠ z in 𝓝 (p,a), (boundaryCollar U).map z ∈ (slabTriadOf D i j).carrier ↔
        0 ≤ f z.1 ∧ z.2 ≤ shortDepth O i := by
  obtain ⟨f,hf,hdf,hsm,hread⟩ := joint_slab_base_regular_germOf D i j h0 hp
  refine ⟨f,hf,hdf,hsm,?_⟩
  have H : Tendsto (Prod.fst : (P ⊕ U) × WidthTwo → P ⊕ U) (𝓝 (p,a)) (𝓝 p) :=
    continuous_fst.continuousAt
  let K := boundaryCollar U
  filter_upwards [H.eventually hread] with z hz
  have ha : collarZero ≤ z.2 := z.2.property.1
  change K.map z ∈ K.map '' (baseOf D i j ×ˢ Icc collarZero (shortDepth O i)) ↔
    0 ≤ f z.1 ∧ z.2 ≤ shortDepth O i
  constructor
  · rintro ⟨q,hq,h⟩
    have he := K.embedding.injective h
    rw [he] at hq
    exact ⟨hz.1 hq.1,hq.2.2⟩
  · exact fun h => ⟨z,⟨hz.2 h.1,ha,h.2⟩,rfl⟩

/-- On R2 the wall product read holds for all four roles at every index,
with no remaining hypothesis (the index-zero certificate discharges it). -/
theorem joint_slab_wall_product_readR2 (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    {p : P ⊕ U} (hp : p ∈ frontier (baseOf (designedFitR2 O) i j)) (a : WidthTwo) :
    ∃ f : P ⊕ U → ℝ, f p = 0 ∧ mvfderiv 𝓘(ℝ,Euclidean4) f p ≠ 0 ∧
      (∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ f q) ∧
      ∀ᶠ z in 𝓝 (p,a), (boundaryCollar U).map z ∈ (slabTriadOf (designedFitR2 O) i j).carrier ↔
        0 ≤ f z.1 ∧ z.2 ≤ shortDepth O i :=
  joint_slab_wall_product_readOf (designedFitR2 O) i j
    (fun _ hi => hi ▸ designedFitR2_zero_no_extra O) hp a

end Poincare4D.H2N
