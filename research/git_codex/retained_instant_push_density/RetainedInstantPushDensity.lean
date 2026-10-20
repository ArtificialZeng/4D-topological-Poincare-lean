import RetainedClosedComponents

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.RetainedInstantPushDensity
open RetainedClosedComponents
universe u
variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- Every time of the actual original trajectory stays in the SAME retained
A-component. This statement needs only H0=id, not positive-time range control
or local connectedness of A or X. -/
theorem instant_push_mem_retained (H : C(unitInterval × A,A))
    (h0 : ∀z : A,H (0,z)=z) {x : X} (hx : x∈retained A) (s : unitInterval) :
    (H (s,⟨x,hx.1⟩):X)∈retained A := by
  let f : unitInterval→X := fun t=>(H (t,⟨x,hx.1⟩):X)
  have hf : Continuous f := continuous_subtype_val.comp
    (H.continuous.comp (continuous_id.prodMk continuous_const))
  have he : f 0=x := congrArg Subtype.val (h0 ⟨x,hx.1⟩)
  have hs : range f⊆connectedComponentIn A x :=
    (isPreconnected_range hf).subset_connectedComponentIn ⟨0,he⟩ (by
      rintro _ ⟨t,rfl⟩
      exact (H (t,⟨x,hx.1⟩)).property)
  exact component_subset_retained hx (hs ⟨s,rfl⟩)

variable [LocallyConnectedSpace X] {B : Set X}
variable (hA : IsClosed A) (hB : IsOpen B) (hBA : B⊆A)
  (H : C(unitInterval × A,A))
  (h0 : ∀z : A,H (0,z)=z)
  (hpos : ∀s : unitInterval,0<(s:ℝ)→∀z : A,(H (s,z):X)∈B)
include hA hB hBA H h0 hpos

/-- Every retained point is a genuine zero-time limit of retained positive-time
points in B. Hence closure(retained A intersect B) is exactly retained A. -/
theorem closure_retained_inter : closure (retained A∩B)=retained A := by
  apply Subset.antisymm
  · exact closure_minimal inter_subset_left (isClosed_retained hA hB hBA H h0 hpos)
  · intro x hx
    let f : unitInterval→X := fun t=>(H (t,⟨x,hx.1⟩):X)
    have hf : Continuous f := continuous_subtype_val.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const))
    have he : f 0=x := congrArg Subtype.val (h0 ⟨x,hx.1⟩)
    have hzero : (0 : unitInterval)∈closure (Ioi (0 : unitInterval)) := by
      rw [closure_Ioi' (show (Ioi (0 : unitInterval)).Nonempty from
        ⟨1,by change (0 : ℝ)<1;exact zero_lt_one⟩)]
      exact (show (0 : unitInterval)≤0 from le_rfl)
    have hmem : f 0∈closure (f '' Ioi (0 : unitInterval)) :=
      mem_closure_image hf.continuousAt hzero
    have hsub : f '' Ioi (0 : unitInterval)⊆retained A∩B := by
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨instant_push_mem_retained H h0 hx t,hpos t ht ⟨x,hx.1⟩⟩
    have hlimit := closure_mono hsub hmem
    rwa [he] at hlimit

/-- The retained closed set is regular closed: its actual interior is dense.
This rules out an isolated empty-interior level face as a retained piece. -/
theorem retained_eq_closure_interior : retained A=closure (interior (retained A)) := by
  apply Subset.antisymm
  · have ho := isOpen_retained_inter hA hB hBA H h0 hpos
    have hs : retained A∩B⊆interior (retained A) :=
      interior_maximal inter_subset_left ho
    have hd : retained A⊆closure (retained A∩B) :=
      le_of_eq (closure_retained_inter hA hB hBA H h0 hpos).symm
    exact hd.trans (closure_mono hs)
  · exact closure_minimal interior_subset (isClosed_retained hA hB hBA H h0 hpos)

end Poincare4D.RetainedInstantPushDensity
