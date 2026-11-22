import A2XPush
import H2FRefutations

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open H1.Handle H1.Handle.H1F DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The actual physical ends are preconnected via the corresponding
retractions of the anchored capped cobordism. -/
theorem side_preconnected (seed : OriginalRealization U) (s : Side) :
    IsPreconnected (sideSet U s) := by
  let : ContractibleSpace (W U) := seed.contractible
  cases s with
  | bottom =>
    have hr : Surjective seed.bottom_retraction := fun p =>
      ⟨bottom (U : Set P) p, DFunLike.congr_fun seed.bottom_retracts p⟩
    have h := isPreconnected_range
      ((bottom (U : Set P)).continuous.comp seed.bottom_retraction.continuous)
    rw [range_comp, hr.range_eq, image_univ] at h
    exact h
  | top =>
    have hr : Surjective seed.top_retraction := fun p =>
      ⟨top (U : Set P) p, DFunLike.congr_fun seed.top_retracts p⟩
    have h := isPreconnected_range
      ((top (U : Set P)).continuous.comp seed.top_retraction.continuous)
    rw [range_comp, hr.range_eq, image_univ] at h
    exact h

theorem side_exterior_of_positive_tail (O : AnchoredOutput seed) (s : Side)
    {n : ℕ} (hn : 0 < n) :
    (sideSet U s ∩ (O.ends.raw.tail n)ᶜ).Nonempty := by
  let R := anchoredOriginalRealization seed
  have hK : R.original_exhaustion 0 ⊆ (O.ends.raw.tail n)ᶜ :=
    R.original_exhaustion_inside 0 |>.trans
      (interior_subset.trans (O.provenance.exhaustion_disjoint hn (Nat.zero_le _)))
  obtain ⟨u,hbot,htop⟩ := anchoredOriginalRealization_zero_contains_side_points seed
  cases s with
  | bottom => exact ⟨bottom (U : Set P) u.val, mem_range_self _, hK hbot⟩
  | top => exact ⟨top (U : Set P) u, mem_range_self _, hK htop⟩

/-- The open region between distinct nested cuts contains a point on each
physical end, so a collar rectangle can be carved around such a point. -/
theorem side_meets_open_shell (O : AnchoredOutput seed) (s : Side)
    {n m : ℕ} (hnm : n < m) :
    (sideSet U s ∩ (interior (O.ends.raw.tail n) \ O.ends.raw.tail m)).Nonempty := by
  let T := O.ends.raw.tail
  have hlt : T m ⊆ interior (T n) :=
    (tail_antitone (O := O) hnm).trans (O.ends.raw.nested n)
  have hm : 0 < m := Nat.zero_lt_of_lt hnm
  obtain ⟨x,hxf,hxs⟩ := positive_frontier_meets_side O s hm
  have hx : x ∈ T m := (O.ends.raw.closed m).frontier_subset hxf
  have hcover : sideSet U s ⊆ interior (T n) ∪ (T m)ᶜ := by
    intro y _
    by_cases hy : y ∈ T m
    · exact Or.inl (hlt hy)
    · exact Or.inr hy
  exact side_preconnected seed s _ _ isOpen_interior (O.ends.raw.closed m).isOpen_compl
    hcover ⟨x, hxs, hlt hx⟩ (side_exterior_of_positive_tail O s hm)

def lowerSide (w : Windows O) (i : ℕ) : Side :=
  if w.first i % 2 = 1 then .top else .bottom

def upperSide (w : Windows O) (i : ℕ) : Side :=
  if w.first i % 2 = 1 then .bottom else .top

theorem lowerSide_eq (w : Windows O) (i : ℕ) : sideSet U (lowerSide w i) = w.lowerEnd i := by
  unfold lowerSide Windows.lowerEnd
  split <;> rfl

theorem upperSide_eq (w : Windows O) (i : ℕ) : sideSet U (upperSide w i) = w.upperEnd i := by
  unfold upperSide Windows.upperEnd
  split <;> rfl

theorem sides_opposite (w : Windows O) (i : ℕ) :
    (lowerSide w i = .bottom ∧ upperSide w i = .top) ∨
      (lowerSide w i = .top ∧ upperSide w i = .bottom) := by
  unfold lowerSide upperSide
  split <;> simp_all

def endBases (U : Opens P) : Side → Set (P ⊕ U)
  | .bottom => range Sum.inl
  | .top => range Sum.inr

theorem isOpen_endBases (s : Side) : IsOpen (endBases U s) := by
  cases s
  · exact isOpen_range_inl
  · exact isOpen_range_inr

def collarZero : WidthTwo := ⟨0, by norm_num⟩

def foot (U : Opens P) (m : P ⊕ U) : W U := (boundaryCollar U).map (m,collarZero)

theorem foot_continuous (U : Opens P) : Continuous (foot U) :=
  (boundaryCollar U).map.continuous.comp (continuous_id.prodMk continuous_const)

theorem foot_image_endBases (s : Side) : foot U '' endBases U s = sideSet U s := by
  cases s
  · change foot U '' range Sum.inl = range (bottom (U : Set P))
    rw [← range_comp]
    exact congrArg range (funext (boundaryCollar U).base_bottom)
  · change foot U '' range Sum.inr = range (top (U : Set P))
    rw [← range_comp]
    exact congrArg range (funext (boundaryCollar U).base_top)

theorem level_of_footprint {s : Side} {m : P ⊕ U} (hm : m ∈ endBases U s) (a : WidthTwo) :
    level U ((boundaryCollar U).map (m,a)) =
      match s with
      | .bottom => (a : ℝ) / 8
      | .top => 1 - (a : ℝ) / 8 := by
  cases s
  · obtain ⟨p,rfl⟩ := hm
    rfl
  · obtain ⟨u,rfl⟩ := hm
    rfl

end Poincare4D.A2X
