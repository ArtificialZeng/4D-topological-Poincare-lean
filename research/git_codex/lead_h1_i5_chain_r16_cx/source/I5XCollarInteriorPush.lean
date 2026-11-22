import I5XFrontierPush

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Only the marked compact set is needed for the level retract. The open
neighborhood and the retract are controlled by the same band. -/
theorem frontier_retract_around_marked_compact {X B K : Set (W U)}
    (N : NeatFrontier U X) (hB : IsOpen B) (hK : IsCompact K)
    (hKF : K ⊆ frontier X) (hKB : K ⊆ B) :
    ∃ O : Set (W U), IsOpen O ∧ K ⊆ O ∧ O ⊆ B ∧
      ∃ r : C(O, frontier X),
        (∀ x : O, x.val ∈ frontier X → (r x).val = x.val) ∧
        (∀ x : O, (r x).val ∈ B) ∧
        (∀ x : O, x.val ∈ interiorStratum U → (r x).val ∈ interiorStratum U) := by
  obtain ⟨R, hR, hKR, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N K hK (hKF.trans N.frontier_subset)
  let V : Set (W U) := R ∩ {w | |N.c - N.ρ w| < ε}
  have hV : IsOpen V := hR.inter
    (isOpen_lt (continuous_const.sub N.smooth.continuous).abs continuous_const)
  have hKV : K ⊆ V := by
    intro w hw
    refine ⟨hKR hw, ?_⟩
    change |N.c - N.ρ w| < ε
    rw [N.frontier_subset (hKF hw), sub_self, abs_zero]
    exact hε
  let clock : V → ℝ := fun w => N.c - N.ρ w.val
  have ht : Continuous clock := continuous_const.sub (N.smooth.continuous.comp continuous_subtype_val)
  have htime (w : V) : clock w ∈ Ioo (-ε) ε := abs_lt.mp w.property.2
  let f : V → W U := fun w => C.fflow (w.val, clock w)
  have hf : Continuous f := C.fflow_smooth.continuousOn.comp_continuous
    (continuous_subtype_val.prodMk ht) (fun w => ⟨w.property.1, htime w⟩)
  have hfX (w : V) : f w ∈ frontier X := by
    rw [neat_frontier_eq N]
    change N.ρ (C.fflow (w.val, clock w)) = N.c
    rw [C.fflow_level w.val w.property.1 (clock w) (htime w)]
    simp [clock]
  have hfix (w : V) (hw : w.val ∈ frontier X) : f w = w.val := by
    have hzero : clock w = 0 := sub_eq_zero.mpr (N.frontier_subset hw).symm
    exact (congrArg (fun t => C.fflow (w.val,t)) hzero).trans (C.fflow_zero w.val w.property.1)
  let O : Set (W U) := Subtype.val '' ((f ⁻¹' B) ∩ (Subtype.val ⁻¹' B))
  have hO : IsOpen O := hV.isOpenMap_subtype_val _ ((hf.isOpen_preimage _ hB).inter
    (continuous_subtype_val.isOpen_preimage _ hB))
  have hOV : O ⊆ V := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hOK : K ⊆ O := by
    intro w hw
    let v : V := ⟨w,hKV hw⟩
    change w ∈ Subtype.val '' ((f ⁻¹' B) ∩ (Subtype.val ⁻¹' B))
    exact ⟨v, ⟨by change f v ∈ B; rw [hfix v (hKF hw)]; exact hKB hw, hKB hw⟩, rfl⟩
  have hOB : O ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  let g : O → V := fun x => ⟨x.val, hOV x.property⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  refine ⟨O, hO, hOK,hOB,⟨fun x => ⟨f (g x),hfX (g x)⟩,(hf.comp hg).subtype_mk _⟩,
    fun x hx => hfix (g x) hx, ?_, ?_⟩
  · intro x
    obtain ⟨z, hz, he⟩ := x.property
    have heq : g x = z := Subtype.ext he.symm
    change f (g x) ∈ B
    rw [heq]
    exact hz.1
  · intro x hx
    change f (g x) ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P))
    rintro (hb | htop)
    · exact hx (Or.inl ((C.fflow_strata x.val (g x).property.1 (clock (g x)) (htime (g x)) .bottom).mp hb))
    · exact hx (Or.inr ((C.fflow_strata x.val (g x).property.1 (clock (g x)) (htime (g x)) .top).mp htop))

/-- Compact mapped circles can move off a physical side through the frontier
while all points of the motion stay in the original open band. -/
theorem frontier_push_compact_in_band {A : Type} [TopologicalSpace A] [CompactSpace A]
    {X B : Set (W U)} (N : NeatFrontier U X) (hB : IsOpen B)
    (f : C(A, frontier X)) (hf : ∀ a, (f a).val ∈ B) :
    ∃ g : C(A, frontier X), ∃ H : f.Homotopy g,
      (∀ p, (H p).val ∈ B) ∧ ∀ a, (g a).val ∈ interiorStratum U := by
  let fv : C(A, W U) := ⟨fun a => (f a).val, continuous_subtype_val.comp f.continuous⟩
  obtain ⟨O,hO,hKO,_,r,hfix,hBand,hInt⟩ :=
    frontier_retract_around_marked_compact N hB (isCompact_range fv.continuous)
      (by rintro _ ⟨a,rfl⟩; exact (f a).property) (by rintro _ ⟨a,rfl⟩; exact hf a)
  obtain ⟨H,hZero,hHO,hI⟩ :=
    exists_interior_push_in_neighborhood hO fv (fun a => hKO (mem_range_self a))
  let F : C(unitInterval × A, frontier X) :=
    r.comp ⟨fun z => ⟨H z,hHO z⟩, H.continuous.subtype_mk _⟩
  let g := F.comp ⟨fun a => (1,a),continuous_const.prodMk continuous_id⟩
  let T : f.Homotopy g := {
    toFun := F
    continuous_toFun := F.continuous
    map_zero_left := by
      intro a
      apply Subtype.ext
      have hw : H (0,a) ∈ frontier X := by rw [hZero]; exact (f a).property
      exact (hfix ⟨H (0,a),hHO (0,a)⟩ hw).trans (hZero a)
    map_one_left := fun _ => rfl }
  exact ⟨g,T,fun p => hBand ⟨H p,hHO p⟩,fun a => hInt ⟨H (1,a),hHO (1,a)⟩ (hI a)⟩

end Poincare4D.H1.Handle.I5X
