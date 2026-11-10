import CompletionProper
import CompactInjectiveChart

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealHandleModel
open Set Metric Topology Function
open Poincare4D.BingShrinking
variable {X : Type} [MetricSpace X]

/-- Restrict a star-like chart to a compact neighborhood lying inside its source.
The boundary of the compact piece does not enter the chart domain. -/
theorem starLikeChart_on_compact {C K : Set X} (c : StarLikeChart C)
    (hK : IsCompact K) (hKN : K.Nonempty) (hCK : C ⊆ interior K)
    (hKS : K ⊆ c.k.source) : Nonempty (StarLikeChart (Subtype.val ⁻¹' C : Set ↥K)) := by
  classical
  haveI : Nonempty ↥K := hKN.to_subtype
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
  let f : ↥K → Cone c.Z := fun x => c.k x
  let U : Set ↥K := Subtype.val ⁻¹' interior K
  have hc : Continuous f := by
    exact continuousOn_iff_continuous_domRestrict.1 (c.k.continuousOn.mono hKS)
  have hi : Injective f := by
    intro x y hxy
    exact Subtype.ext (c.k.injOn (hKS x.2) (hKS y.2) hxy)
  let ko : OpenPartialHomeomorph X (Cone c.Z) :=
    { c.k with open_source := c.isOpen_source, open_target := c.isOpen_target }
  have him : f '' U = c.k '' interior K := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,interior_subset hx⟩,hx,rfl⟩
  have hopen : IsOpen (f '' U) := by
    rw [him]
    exact ko.isOpen_image_of_subset_source isOpen_interior (fun x hx => hKS (interior_subset hx))
  obtain ⟨k,hks,hkt,hkf⟩ := Poincare4D.CompactInjectiveChart.exists_chart_of_injOn_compact
    f isCompact_univ hc.continuousOn (fun x _ y _ hxy => hi hxy)
    (isOpen_interior.preimage continuous_subtype_val) (subset_univ _) hopen
  refine ⟨{
    Z := c.Z
    k := k.toPartialHomeomorph
    isOpen_source := k.open_source
    isOpen_target := k.open_target
    q := c.q
    usc_q := c.usc_q
    nonneg_q := c.nonneg_q
    subset_source := ?_
    image_eq := ?_ }⟩
  · intro x hx
    change x ∈ k.source
    rw [hks]
    exact hCK hx
  · change k '' (Subtype.val ⁻¹' C) = starLike c.q
    rw [← c.image_eq]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(hkf x (hCK hx)).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,interior_subset (hCK hx)⟩,hx,hkf _ (hCK hx)⟩

end Poincare4D.IdealHandleModel
