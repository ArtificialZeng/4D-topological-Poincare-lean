import A2XActual

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.B1X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open H1.Handle DifferentialGeometry.Topology A2X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem atBandEnd_not_interior {A : Set (W U)} {x : W U} {l h : ℝ}
    (hl : 0 < l) (hlh : l < h) (hh : h < 1)
    (hA : A ⊆ level U ⁻¹' Icc l h) (hx : level U x = l ∨ level U x = h) :
    x ∉ interior A := by
  intro hxi
  rcases hx with hx | hx
  · have hs : A ⊆ level U ⁻¹' (Iic 0 ∪ Ici l) := fun y hy => Or.inr (hA hy).1
    apply disjoint_left.mp (band_disjoint_interior le_rfl hl (hlh.trans hh) hs) _ hxi
    change level U x ∈ Icc 0 l
    rw [hx]
    exact ⟨hl.le,le_rfl⟩
  · have hk : h < (1+h)/2 := by linarith
    have hk1 : (1+h)/2 < 1 := by linarith
    have hs : A ⊆ level U ⁻¹' (Iic h ∪ Ici ((1+h)/2)) := fun y hy => Or.inl (hA hy).2
    apply disjoint_left.mp (band_disjoint_interior (hl.trans hlh).le hk hk1 hs) _ hxi
    change level U x ∈ Icc h ((1+h)/2)
    rw [hx]
    exact ⟨le_rfl,hk.le⟩

private theorem yBoundary_subset_slabs (D : FittedPatches w i)
    (hmf : w.middle i ≤ w.finish i) :
    (D.Yplus hmf).boundary ⊆ D.Yslabs.carrier := by
  let A := D.triad (D.yAway ∪ D.yToward) (D.yAway_compact.union D.yToward_compact)
  have h : A.boundary ⊆ A.carrier := by
    rw [A.boundary_eq]
    exact union_subset (union_subset A.lower_in A.side_in) A.upper_in
  change A.boundary ⊆ D.Yslabs.carrier
  have he : A.carrier = D.Yslabs.carrier :=
    D.triad_union_carrier _ _ D.yAway_compact D.yToward_compact
  exact h.trans he.le

private def bandEnd (b : ℝ) : Side → ℝ
  | .bottom => b / 2
  | .top => 1 - b / 2

private theorem foot_at_depth_level (D : FittedPatches w i) {s : Side} {m : P ⊕ U}
    (hm : m ∈ endBases U s) :
    level U ((boundaryCollar U).map (m,D.depth)) = bandEnd D.b s := by
  cases s <;> rw [level_of_footprint hm] <;>
    dsimp [bandEnd, FittedPatches.depth] <;> ring

/-- A physical upper-side resident of the open raw Y shell is exposed
at the corresponding end of the squeezed band. It is outside both
Y slabs, and hence outside every mark of the standalone layout. -/
theorem exposed_Y_frontier (h : E1SelectionR2 w) (i : ℕ) :
    (frontier ((a2Layout h).Yplus i).carrier \ ((a2Layout h).Yplus i).boundary).Nonempty := by
  let D := fittedAt h i
  let hfm := (h.1.2.2.1 i).1
  let hmf := (h.1.2.2.1 i).2.1
  obtain ⟨x,hxs,hx⟩ := side_meets_open_shell O (upperSide w i) hfm
  rw [← foot_image_endBases (U := U)] at hxs
  obtain ⟨m,hm,rfl⟩ := hxs
  have hY : foot U m ∈ w.Y i := ⟨interior_subset hx.1, fun h => hx.2 (interior_subset h)⟩
  have hQ : foot U m ∉ w.Q i := fun h => hx.2 h.1
  let p := (boundaryCollar U).map (m,D.depth)
  have hpR : p ∈ range (D.Yimage hmf.le) :=
    ⟨⟨foot U m,hY⟩,D.track_at_foot (forward_Y_in_whole i hmf.le hY)⟩
  have hpToward : p ∉ D.Yslabs.toward.carrier := by
    rintro ⟨⟨n,a⟩,⟨hn,_⟩,he⟩
    have he' := congrArg Prod.fst ((boundaryCollar U).embedding.injective he)
    change n = m at he'
    subst n
    exact hQ (D.upper_contained m (Or.inl (Or.inl hn)) collarZero D.upperClearance_pos)
  have hpAway : p ∉ D.Yslabs.away.carrier := by
    rintro ⟨⟨n,a⟩,⟨hn,_⟩,he⟩
    have he' := congrArg Prod.fst ((boundaryCollar U).embedding.injective he)
    change n = m at he'
    subst n
    have hs := D.yAway_side hn
    rcases sides_opposite w i with ⟨hl,hu⟩ | ⟨hl,hu⟩
    · rw [hl] at hs
      rw [hu] at hm
      obtain ⟨q,hq⟩ := hs
      obtain ⟨u,hu'⟩ := hm
      exact Sum.inl_ne_inr (hq.trans hu'.symm)
    · rw [hl] at hs
      rw [hu] at hm
      obtain ⟨u,hu'⟩ := hs
      obtain ⟨q,hq⟩ := hm
      exact Sum.inl_ne_inr (hq.trans hu'.symm)
  have hpS : p ∉ D.Yslabs.carrier := fun h => h.elim hpAway hpToward
  have hc : IsClosed D.Yslabs.carrier := (D.Yslabs.away.compact.union D.Yslabs.toward.compact).isClosed
  have hpC : p ∈ (D.Yplus hmf.le).carrier := by
    rw [D.Yplus_carrier]
    exact Or.inl hpR
  have hpNoI : p ∉ interior (D.Yplus hmf.le).carrier := by
    intro hI
    let V := interior (D.Yplus hmf.le).carrier \ D.Yslabs.carrier
    have hV : IsOpen V := isOpen_interior.sdiff hc
    have hVR : V ⊆ range (D.Yimage hmf.le) := by
      rintro y ⟨hy,hys⟩
      have hy' := interior_subset hy
      rw [D.Yplus_carrier] at hy'
      exact hy'.resolve_right hys
    have hR : range (D.Yimage hmf.le) ⊆ level U ⁻¹' Icc (D.b/2) (1-D.b/2) := by
      rintro y ⟨z,rfl⟩
      exact D.track_one_band ⟨⟨z.val,forward_Y_in_whole i hmf.le z.property⟩,rfl⟩
    have hlev : level U p = D.b/2 ∨ level U p = 1-D.b/2 := by
      change level U ((boundaryCollar U).map (m,D.depth)) = _ ∨ _
      rw [foot_at_depth_level D hm]
      cases upperSide w i <;> simp [bandEnd]
    exact atBandEnd_not_interior (by linarith [D.b_pos]) (by linarith [D.b_le])
      (by linarith [D.b_pos]) hR hlev (interior_maximal hVR hV ⟨hI,hpS⟩)
  exact ⟨p,⟨subset_closure hpC,hpNoI⟩,fun hpB => hpS (yBoundary_subset_slabs D hmf.le hpB)⟩

/-- The product markings of the accepted standalone A2 layout cannot
serve as the A3 markings, even with hypothetical rounded atlases. -/
theorem actualA2_no_A3 (h : E1SelectionR2 w)
    (Y : ∀ i, RoundedInput ((a2Layout h).Yplus i))
    (Q : ∀ i, RoundedInput ((a2Layout h).Qplus i)) :
    ¬ A3Target (a2Layout h) Y Q := by
  intro hA
  obtain ⟨x,hx,hnot⟩ := exposed_Y_frontier h 0
  exact hnot ((hA 0).1 hx)

end Poincare4D.B1X
