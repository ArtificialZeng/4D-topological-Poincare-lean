import H2JWallProfile

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H1.Handle
open H2F H2L A2X A2XFit B2S NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem slab_side_read (B : Set (P ⊕ U)) (hB : IsCompact B)
    (lo hi : WidthTwo) (hlt : lo < hi) {m : P ⊕ U} (hm : m ∈ frontier B)
    {a : WidthTwo} (ha : a ∈ Icc lo hi) :
    let Z := footprintTriad (boundaryCollar U) B hB lo hi hlt
    let x : Z.side := ⟨(boundaryCollar U).map (m,a),⟨(m,a),⟨hm,ha⟩,rfl⟩⟩
    ((Z.side_chart x).2:ℝ) = ((a:ℝ)-(lo:ℝ))/((hi:ℝ)-(lo:ℝ)) := by
  let S := frontier B ×ˢ Icc lo hi
  let E := (boundaryCollar U).embedding.homeomorphImage S
  let q : S := ⟨(m,a),⟨hm,ha⟩⟩
  change ((((E.symm (E q)).val.2 : WidthTwo):ℝ)-(lo:ℝ))/((hi:ℝ)-(lo:ℝ)) =
      ((a:ℝ)-(lo:ℝ))/((hi:ℝ)-(lo:ℝ))
  rw [E.symm_apply_apply]

private theorem exposed_wall_frontier {C : Set (W U)} {r : ℝ} {s : Side} {B : Set (P ⊕ U)}
    (hC : IsCompact C) (hB : IsCompact B) (D : ExposedBand C s r B)
    {m : P ⊕ U} (hm : m ∈ frontier B) {a : WidthTwo} (ha : (a:ℝ) ∈ Ioo 0 r) :
    (boundaryCollar U).map (m,a) ∈ frontier C := by
  have hh : (boundaryCollar U).map (m,a) ∈ (boundaryCollar U).map '' (frontier B ×ˢ stripParams r) :=
    ⟨(m,a),⟨hm,ha⟩,rfl⟩
  rw [← D.frontier_strip hC.isClosed hB.isClosed] at hh
  exact hh.1

/-- The exact inherited wall prescription on the old intrinsic marks.
The line and both subintervals are on the same pointwise fixed slab. -/
theorem exposed_wall_prescription {C : Set (W U)} {r : ℝ} {s : Side} {B : Set (P ⊕ U)}
    (hC : IsCompact C) (hB : IsCompact B) (hr : 0 < r) (D : ExposedBand C s r B)
    {m : P ⊕ U} (hm : m ∈ frontier B) :
    let Z := markExposedCarrier hC hB hr D
    (∀ t ∈ Icc (r/6) (r/3), wallPoint U m t ∈ Z.upper) ∧
    (∀ t ∈ Icc (r/3) (r/2), ∃ h : wallPoint U m t ∈ Z.side,
      ((Z.side_chart ⟨wallPoint U m t,h⟩).2:ℝ) = 1 + (-(1/(r/3)))*(t-r/3)) := by
  let lo := bandNear hr D.r_le
  let hi := bandFar hr D.r_le
  constructor
  · intro t ht
    have hlt : t ∈ Icc (0:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2,D.r_le]⟩
    let a : WidthTwo := ⟨t,hlt⟩
    have hea : wallPoint U m t = (boundaryCollar U).map (m,a) := by simp [wallPoint,a,projIcc_of_mem _ hlt]
    rw [hea]
    change _ ∈ intrinsicBoundary C ∩ (stripDepth s) ⁻¹' Iic (lo:ℝ)
    refine ⟨Or.inl (exposed_wall_frontier hC hB D hm ⟨by linarith [ht.1],by linarith [ht.2]⟩),?_⟩
    change stripDepth s ((boundaryCollar U).map (m,a)) ≤ r/3
    rw [stripDepth_on (D.base_on (hB.isClosed.frontier_subset hm))]
    exact ht.2
  · intro t ht
    have hlt : t ∈ Icc (0:ℝ) 2 := ⟨by linarith [ht.1],by linarith [ht.2,D.r_le]⟩
    let a : WidthTwo := ⟨t,hlt⟩
    have hea : wallPoint U m t = (boundaryCollar U).map (m,a) := by simp [wallPoint,a,projIcc_of_mem _ hlt]
    have ha : a ∈ Icc lo hi := ⟨ht.1,by change t ≤ 2*r/3; linarith [ht.2]⟩
    let T := markExposedCarrier hC hB hr D
    have hx : (boundaryCollar U).map (m,a) ∈ T.side := ⟨(m,a),⟨hm,ha⟩,rfl⟩
    refine ⟨hea.symm ▸ hx,?_⟩
    rw [show (⟨wallPoint U m t,hea.symm ▸ hx⟩ : T.side) = ⟨(boundaryCollar U).map (m,a),hx⟩
      from Subtype.ext hea]
    let Z := footprintTriad (boundaryCollar U) B hB lo hi (bandNear_lt_far hr D.r_le)
    let x : Z.side := ⟨(boundaryCollar U).map (m,a),⟨(m,a),⟨hm,ha⟩,rfl⟩⟩
    change 1-((Z.side_chart x).2:ℝ) = 1 + (-(1/(r/3)))*(t-r/3)
    rw [slab_side_read B hB lo hi (bandNear_lt_far hr D.r_le) hm ha]
    change 1-(t-r/3)/(2*r/3-r/3) = _
    rw [show 2*r/3-r/3 = r/3 from by ring,div_eq_mul_inv,one_div]
    ring

/-- This applies even after a slab-fixed motion if the old marked values
are retained on this wall. Such a motion cannot repair the marked splice. -/
theorem exposed_wall_no_inherited_height {C : Set (W U)} {r : ℝ} {s : Side} {B : Set (P ⊕ U)}
    (hC : IsCompact C) (hB : IsCompact B) (hr : 0 < r) (D : ExposedBand C s r B)
    {m : P ⊕ U} (hm : m ∈ frontier B) :
    let Z := markExposedCarrier hC hB hr D
    ¬ ∃ F : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ F ∧
      (∀ x ∈ Z.upper, F x = 1) ∧
      (∀ x : Z.side, F x.val = ((Z.side_chart x).2:ℝ)) := by
  dsimp only
  rintro ⟨F,hF,hu,hs⟩
  obtain ⟨h₁,h₂⟩ := exposed_wall_prescription hC hB hr D hm
  have hk : -(1/(r/3)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (by positivity))
  exact wall_splice_not_smooth m (a := r/6) (b := r/3) (c := r/2) (by linarith) (by linarith) (by linarith)
    (by linarith [D.r_le]) hk (fun t ht => hu _ (h₁ t ht))
    (fun t ht => by obtain ⟨h,he⟩ := h₂ t ht; exact (hs ⟨_,h⟩).trans he) hF

end Poincare4D.H2J
