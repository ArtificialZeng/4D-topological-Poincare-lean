import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.IntervalTriviality
import Mathlib.Topology.Algebra.Support

noncomputable section

/-! Actual supported lifts of interval-raising maps, obtained by the closed
two-piece lift-and-paste theorem, with no preassigned global lift. -/

noncomputable section
set_option autoImplicit false
namespace PunctureSmoothing.Microbundle
open Set Topology TopologicalSpace
open scoped ContinuousMap

variable {E A T : Type*} [NormedAddCommGroup E]
  [TopologicalSpace A] [TopologicalSpace T]

/-- Raise the interval coordinate to a prescribed continuous lower bound. -/
def intervalRaise (lam : C(A,unitInterval)) : C(A×unitInterval,A×unitInterval) :=
  ⟨fun p => (p.1,max p.2 (lam p.1)),
    continuous_fst.prodMk (continuous_snd.max (lam.continuous.comp continuous_fst))⟩

/-- A genuine lift of the supported raising map. The entire fibre over the
already-raised region is fixed wherever the representative is defined. The
only triviality input is the actual restriction over V × I. -/
theorem exists_intervalRaise_lift (ξ : Microbundle E (A×unitInterval) T)
    (lam : C(A,unitInterval)) (V : Opens A)
    (hsupp : tsupport (fun a => (lam a : ℝ)) ⊆ V)
    (ht : (pullback ξ (intervalNeighbourhoodInclusion V)).IsTrivial) :
    ∃ R : BundleMapRepresentative ξ ξ (intervalRaise lam),
      ∀ z∈R.source,lam (ξ.projection z).1≤(ξ.projection z).2 → R.toFun z=z := by
  let C0 : Set (A×unitInterval) := {p | lam p.1≤p.2}
  let C1 : Set (A×unitInterval) := Prod.fst ⁻¹' tsupport (fun a => (lam a : ℝ))
  have hC0 : IsClosed C0 := isClosed_le (lam.continuous.comp continuous_fst) continuous_snd
  have hC1 : IsClosed C1 := isClosed_closure.preimage continuous_fst
  have hcover : C0∪C1=univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    by_cases hp : p.1∈tsupport (fun a => (lam a : ℝ))
    · exact Or.inr hp
    · apply Or.inl
      have hz : lam p.1=0 := Subtype.ext (image_eq_zero_of_notMem_tsupport (f := fun a => (lam a : ℝ)) hp)
      change lam p.1≤p.2
      rw [hz]
      exact unitInterval.nonneg _
  let j : C(C1,V×unitInterval) :=
    ⟨fun p => (⟨p.val.1,hsupp p.property⟩,p.val.2),
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)⟩
  let i : C(C1,A×unitInterval) := ⟨Subtype.val,continuous_subtype_val⟩
  have he : (intervalNeighbourhoodInclusion V).comp j=i := ContinuousMap.ext (fun _ => rfl)
  have hc := pullbackCompositionGermEquiv ξ (intervalNeighbourhoodInclusion V) j
  rw [he] at hc
  have ht1 : (pullback ξ i).IsTrivial :=
    IsTrivial.of_germEquiv hc.symm (ht.pullback j)
  obtain ⟨g1⟩ := ht1
  apply exists_lift_of_closed_retraction_cover ξ C0 C1 hC0 hC1 hcover (intervalRaise lam)
    _ _ g1
  · intro p hp
    exact Prod.ext rfl (max_eq_left hp)
  · intro p hp
    exact hp

end PunctureSmoothing.Microbundle
