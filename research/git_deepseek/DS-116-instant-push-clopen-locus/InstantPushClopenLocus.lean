/-
DS116: clopen original closed-tail component loci for an actual instant push.

For a locally connected ambient space `X`, a closed set `A`, an open set
`B ⊆ A`, and a continuous `H : C(I × A, A)` which is the identity at time
zero and maps every strictly-positive-time value into `B`, the intrinsic
`A`-component of `x` is exactly the preimage, under the time-one endpoint
map, of the ambient `B`-component of the endpoint.  Consequently every
intrinsic `A`-component is clopen, and the locus of points whose ambient
`A`-component is compact is clopen.

This consumes DS115's actual instant-push component closure.  It does not
assert local connectedness of `A`, compactness of a union of components, or
the final geometric theorem.
-/
import InstantPushComponents
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
set_option autoImplicit false
open Set
open scoped ContinuousMap

namespace Poincare4D.InstantPushClopenLocus
universe u

variable {X : Type u} [TopologicalSpace X] [LocallyConnectedSpace X]
variable {A B : Set X}

omit [LocallyConnectedSpace X] in
/-- Points with the same time-one `B`-component have the same ambient
`A`-component.  This is DS115's closure theorem combined with
`connectedComponentIn_eq`. -/
private theorem ambient_component_eq_of_mem_B_component
    (hA : IsClosed A) (hBA : B ⊆ A)
    (H : C(unitInterval × A, A))
    (h0 : ∀ z : A, H (0, z) = z)
    (hpos : ∀ s : unitInterval, 0 < (s : ℝ) → ∀ z : A, (H (s, z) : X) ∈ B)
    {x z : A}
    (hzB : (H (1, z) : X) ∈ connectedComponentIn B (H (1, x) : X)) :
    connectedComponentIn A (z : X) = connectedComponentIn A (x : X) := by
  have hBcomp : connectedComponentIn B (H (1, z) : X) =
      connectedComponentIn B (H (1, x) : X) :=
    (connectedComponentIn_eq hzB).symm
  calc
    connectedComponentIn A (z : X)
        = closure (connectedComponentIn B (H (1, z) : X)) :=
          Poincare4D.InstantPushComponents.component_eq_closure_of_instant_push
            A B hA hBA H h0 hpos (z : X) z.property
    _ = closure (connectedComponentIn B (H (1, x) : X)) := by rw [hBcomp]
    _ = connectedComponentIn A (x : X) :=
          (Poincare4D.InstantPushComponents.component_eq_closure_of_instant_push
            A B hA hBA H h0 hpos (x : X) x.property).symm

omit [LocallyConnectedSpace X] in
/-- Intrinsic components with the same time-one `B`-component have the same
ambient `A`-component.  The positive-time trajectory supplies membership in
the endpoint `B`-component. -/
private theorem ambient_component_eq_of_mem_connectedComponent
    (hA : IsClosed A) (hBA : B ⊆ A)
    (H : C(unitInterval × A, A))
    (h0 : ∀ z : A, H (0, z) = z)
    (hpos : ∀ s : unitInterval, 0 < (s : ℝ) → ∀ z : A, (H (s, z) : X) ∈ B)
    {x z : A} (hz : z ∈ connectedComponent x) :
    connectedComponentIn A (z : X) = connectedComponentIn A (x : X) :=
  ambient_component_eq_of_mem_B_component hA hBA H h0 hpos <|
    Poincare4D.InstantPushComponents.positive_time_mem_B_component
      H hpos (x : X) x.property z hz 1 (by norm_num)

omit [LocallyConnectedSpace X] in
/-- The intrinsic `A`-component of `x` is exactly the preimage under the
time-one endpoint map of the ambient `B`-component of `H(1,x)`. -/
theorem component_eq_preimage_endpoint_component
    (hA : IsClosed A) (hBA : B ⊆ A)
    (H : C(unitInterval × A, A))
    (h0 : ∀ z : A, H (0, z) = z)
    (hpos : ∀ s : unitInterval, 0 < (s : ℝ) → ∀ z : A, (H (s, z) : X) ∈ B)
    (x : A) :
    connectedComponent x =
      (fun z : A => (H (1, z) : X)) ⁻¹'
        connectedComponentIn B (H (1, x) : X) := by
  ext z
  change z ∈ connectedComponent x ↔
    (H (1, z) : X) ∈ connectedComponentIn B (H (1, x) : X)
  constructor
  · intro hz
    exact Poincare4D.InstantPushComponents.positive_time_mem_B_component
      H hpos (x : X) x.property z hz 1 (by norm_num)
  · intro hz
    have heqA : connectedComponentIn A (z : X) =
        connectedComponentIn A (x : X) :=
      ambient_component_eq_of_mem_B_component hA hBA H h0 hpos hz
    have hzA : (z : X) ∈ connectedComponentIn A (x : X) := by
      rw [← heqA]
      exact mem_connectedComponentIn z.property
    rw [connectedComponentIn_eq_image x.property] at hzA
    obtain ⟨w, hw, hwz⟩ := hzA
    have hwz' : w = z := Subtype.ext hwz
    simpa [hwz'] using hw

/-- Every intrinsic `A`-component is clopen. -/
theorem isClopen_component_of_instant_push
    (hA : IsClosed A) (hB : IsOpen B) (hBA : B ⊆ A)
    (H : C(unitInterval × A, A))
    (h0 : ∀ z : A, H (0, z) = z)
    (hpos : ∀ s : unitInterval, 0 < (s : ℝ) → ∀ z : A, (H (s, z) : X) ∈ B)
    (x : A) :
    IsClopen (connectedComponent x) := by
  refine ⟨isClosed_connectedComponent, ?_⟩
  rw [component_eq_preimage_endpoint_component hA hBA H h0 hpos x]
  have hF : Continuous (fun z : A => (H (1, z) : X)) :=
    continuous_subtype_val.comp
      (H.continuous.comp (continuous_const.prodMk continuous_id))
  exact (hB.connectedComponentIn (x := (H (1, x) : X))).preimage hF

/-- The locus of points whose ambient `A`-component is compact is clopen.
Compactness is constant along each intrinsic component, and each intrinsic
component is an open neighborhood of its points.  No compactness of a union
of components is asserted. -/
theorem isClopen_compact_component_locus_of_instant_push
    (hA : IsClosed A) (hB : IsOpen B) (hBA : B ⊆ A)
    (H : C(unitInterval × A, A))
    (h0 : ∀ z : A, H (0, z) = z)
    (hpos : ∀ s : unitInterval, 0 < (s : ℝ) → ∀ z : A, (H (s, z) : X) ∈ B) :
    IsClopen {z : A | IsCompact (connectedComponentIn A (z : X))} := by
  have hopen : IsOpen {z : A | IsCompact (connectedComponentIn A (z : X))} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hCopen : IsOpen (connectedComponent z) :=
      (isClopen_component_of_instant_push hA hB hBA H h0 hpos z).2
    refine Filter.mem_of_superset (hCopen.mem_nhds mem_connectedComponent) ?_
    intro w hw
    show IsCompact (connectedComponentIn A (w : X))
    rw [ambient_component_eq_of_mem_connectedComponent
      hA hBA H h0 hpos hw]
    exact hz
  have hclosed : IsClosed {z : A | IsCompact (connectedComponentIn A (z : X))} :=
    isOpen_compl_iff.mp <| by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have hz' : ¬ IsCompact (connectedComponentIn A (z : X)) := by
        simpa using hz
      have hCopen : IsOpen (connectedComponent z) :=
        (isClopen_component_of_instant_push hA hB hBA H h0 hpos z).2
      refine Filter.mem_of_superset (hCopen.mem_nhds mem_connectedComponent) ?_
      intro w hw
      change ¬ IsCompact (connectedComponentIn A (w : X))
      intro hwcomp
      exact hz' (by
        simpa [ambient_component_eq_of_mem_connectedComponent
          hA hBA H h0 hpos hw] using hwcomp)
  exact ⟨hclosed, hopen⟩

end Poincare4D.InstantPushClopenLocus
