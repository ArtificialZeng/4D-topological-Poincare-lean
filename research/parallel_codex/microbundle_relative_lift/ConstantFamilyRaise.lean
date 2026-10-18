import Poincare4D.Freedman.Smoothing.Microbundle.IntervalRaiseLift

/-! Raising transport through an equivalence with a constant family. The
reference microbundle need not be trivial. Every intermediate chart domain is
retained, and fibres above the raising threshold are fixed as actual maps. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology
open scoped ContinuousMap

variable {E A T₀ T : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace A] [TopologicalSpace T₀] [TopologicalSpace T]

/-- Raise time in a constant family while retaining its actual physical point.
This makes sense even when the reference microbundle is nontrivial. -/
def constantFamilyRaise (ξ : Microbundle E A T₀) (lam : C(A, unitInterval)) :
    C(PullbackTotal ξ (ContinuousMap.fst : C(A × unitInterval, A)),
      PullbackTotal ξ (ContinuousMap.fst : C(A × unitInterval, A))) :=
  ⟨fun z ↦ ⟨((z.val.1.1, max z.val.1.2 (lam z.val.1.1)), z.val.2), z.property⟩,
    (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).max
        (lam.continuous.comp
          (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))))).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

namespace GermEquiv

variable {ξ : Microbundle E A T₀} {η : Microbundle E (A × unitInterval) T}

/-- Conjugate constant-family raising by an actual germ equivalence. Its open
source checks both inverse-chart and changed-time forward-chart domains. -/
def intervalRaiseLift
    (e : GermEquiv (Microbundle.pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))) η)
    (lam : C(A, unitInterval)) : BundleMapRepresentative η η (intervalRaise lam) := by
  let q := (constantFamilyRaise ξ lam) ∘ e.chart.symm
  have hq : ContinuousOn q e.chart.target :=
    (constantFamilyRaise ξ lam).continuous.comp_continuousOn e.chart.continuousOn_symm
  refine
    { source := e.chart.target ∩ q ⁻¹' e.chart.source
      open_source := hq.isOpen_inter_preimage e.chart.open_target e.chart.open_source
      section_mem_source := ?_
      toFun := e.chart ∘ q
      continuousOn_toFun := e.chart.continuousOn.comp
        (hq.mono inter_subset_left) (fun _ hz ↦ hz.2)
      map_section := ?_
      projection_eq := ?_
      fibre_injective := ?_ }
  · intro p
    refine ⟨e.section_mem_target p, ?_⟩
    change constantFamilyRaise ξ lam (e.chart.symm (η.sectionMap p)) ∈ e.chart.source
    rw [show e.chart.symm (η.sectionMap p) =
      (Microbundle.pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))).sectionMap p
      from e.symm.map_section p]
    exact e.section_mem_source (intervalRaise lam p)
  · intro p
    change e.chart (constantFamilyRaise ξ lam (e.chart.symm (η.sectionMap p))) = _
    rw [show e.chart.symm (η.sectionMap p) =
      (Microbundle.pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))).sectionMap p
      from e.symm.map_section p]
    exact e.map_section (intervalRaise lam p)
  · intro z hz
    exact (e.projection_eq (q z) hz.2).trans
      (congrArg (intervalRaise lam) (e.symm.projection_eq z hz.1))
  · intro p z hz w hw heq
    have hqeq : q z = q w := e.chart.injOn hz.1.2 hw.1.2 heq
    apply e.chart.symm.injOn hz.1.1 hw.1.1
    apply Subtype.ext
    apply Prod.ext
    · exact (e.symm.projection_eq z hz.1.1).trans
        ((show η.projection z = p from hz.2).trans
          ((show η.projection w = p from hw.2).symm.trans
            (e.symm.projection_eq w hw.1.1).symm))
    · have hh := congrArg (fun z : PullbackTotal ξ
        (ContinuousMap.fst : C(A × unitInterval, A)) ↦ z.val.2) hqeq
      exact hh

@[simp] theorem intervalRaiseLift_source
    (e : GermEquiv (Microbundle.pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))) η)
    (lam : C(A, unitInterval)) :
    (e.intervalRaiseLift lam).source = e.chart.target ∩
      {z | constantFamilyRaise ξ lam (e.chart.symm z) ∈ e.chart.source} := rfl

/-- The true fibrewise formula is e at raised time, after e inverse at the
original time, retaining the same physical reference total-space point. -/
@[simp] theorem intervalRaiseLift_apply
    (e : GermEquiv (Microbundle.pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))) η)
    (lam : C(A, unitInterval)) (z : T) :
    (e.intervalRaiseLift lam).toFun z =
      e.chart (constantFamilyRaise ξ lam (e.chart.symm z)) := rfl

private theorem constantFamilyRaise_eq_self
    (e : GermEquiv (Microbundle.pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))) η)
    (lam : C(A, unitInterval)) {z : T} (hz : z ∈ e.chart.target)
    (ht : lam (η.projection z).1 ≤ (η.projection z).2) :
    constantFamilyRaise ξ lam (e.chart.symm z) = e.chart.symm z := by
  have hp := e.symm.projection_eq z hz
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change max (e.chart.symm z).val.1.2 (lam (e.chart.symm z).val.1.1) = _
      exact max_eq_left (by
        change (e.chart.symm z).val.1 = η.projection z at hp
        simpa only [hp] using ht)
  · rfl

/-- Fixed-time points in the original inverse-chart domain require no extra
shrinking to enter the transported representative source. -/
theorem intervalRaiseLift_mem_source_of_le
    (e : GermEquiv (Microbundle.pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))) η)
    (lam : C(A, unitInterval)) {z : T} (hz : z ∈ e.chart.target)
    (ht : lam (η.projection z).1 ≤ (η.projection z).2) :
    z ∈ (e.intervalRaiseLift lam).source := by
  refine ⟨hz, ?_⟩
  change constantFamilyRaise ξ lam (e.chart.symm z) ∈ e.chart.source
  rw [constantFamilyRaise_eq_self e lam hz ht]
  exact e.chart.map_target hz

/-- Above the threshold, the actual representative fixes the whole fibre on
its source, not just its section or its equivalence class of germs. -/
theorem intervalRaiseLift_eq_self
    (e : GermEquiv (Microbundle.pullback ξ (ContinuousMap.fst : C(A × unitInterval, A))) η)
    (lam : C(A, unitInterval)) {z : T}
    (hz : z ∈ (e.intervalRaiseLift lam).source)
    (ht : lam (η.projection z).1 ≤ (η.projection z).2) :
    (e.intervalRaiseLift lam).toFun z = z := by
  rw [intervalRaiseLift_apply, constantFamilyRaise_eq_self e lam hz.1 ht]
  exact e.chart.right_inv hz.1

end GermEquiv
end PunctureSmoothing.Microbundle
