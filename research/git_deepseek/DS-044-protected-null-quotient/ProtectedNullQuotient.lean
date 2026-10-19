import NullDecomposition
import Mathlib.Topology.Homeomorph.Lemmas
noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D Poincare4D.BingShrinking
namespace DS044ProtectedNullQuotient
variable {X Q ι : Type*} [MetricSpace X]
variable (E : ι → Set X) (q : X → Q) (B : Set X)
variable (hq : ∀ x y, q x = q y ↔ nullRel E x y)
variable (hB : ∀ i, Disjoint (E i) B)
include hq hB

/-- A point of the protected set is alone in its fibre: the exact relation law can only relate it to
itself, because no member of the null family meets `B`. -/
theorem fiber_singleton_of_mem_protected {x : X} (hx : x ∈ B) :
    q ⁻¹' {q x} = {x} := by
  ext y
  constructor
  · intro hy
    have hqy : q y = q x := hy
    rcases (hq y x).mp hqy with h | ⟨i, hyE, hxE⟩
    · rw [h]
      rfl
    · exact absurd hx ((Set.disjoint_left.mp (hB i)) hxE)
  · intro hy
    have hyx : y = x := mem_singleton_iff.mp hy
    rw [hyx]
    rfl

/-- The saturation of the protected set under the quotient is the protected set itself. -/
theorem preimage_image_protected : q ⁻¹' (q '' B) = B := by
  ext x
  constructor
  · rintro ⟨b, hb, hqb⟩
    have hxb : q x = q b := hqb.symm
    rcases (hq x b).mp hxb with h | ⟨i, hxE, hbE⟩
    · rw [h]
      exact hb
    · exact absurd hb ((Set.disjoint_left.mp (hB i)) hbE)
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The quotient map is injective on the protected set. -/
theorem injOn_protected : Set.InjOn q B := by
  intro x hx y hy hxy
  rcases (hq x y).mp hxy with h | ⟨i, hxE, hyE⟩
  · exact h
  · exact absurd hy ((Set.disjoint_left.mp (hB i)) hyE)

/-- No nontrivial fibre meets the protected set. -/
theorem nontrivial_fiber_disjoint_protected (y : Q)
    (hy : (q ⁻¹' {y}).Nontrivial) :
    Disjoint (q ⁻¹' {y}) B := by
  rw [Set.disjoint_left]
  intro x hxf hxB
  have hqx : q x = y := hxf
  have hsingle : q ⁻¹' {q x} = {x} := fiber_singleton_of_mem_protected E q B hq hB hxB
  have hfib : q ⁻¹' {y} = {x} := by
    rw [← hqx]
    exact hsingle
  obtain ⟨a, ha, b, hb, hab⟩ := hy
  rw [hfib] at ha hb
  exact hab ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm)

/-- The ORIGINAL quotient map, restricted to the protected set, is a homeomorphism onto its image;
the pointwise equality exhibits the restriction literally. -/
theorem exists_protected_homeomorph [TopologicalSpace Q] [T2Space Q]
    (hqc : Continuous q) (hBc : IsCompact B) :
    ∃ h : B ≃ₜ (q '' B), ∀ b : B, (h b).val = q b.val := by
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp hBc
  let f : B → (q '' B) := fun b => ⟨q ↑b, ⟨↑b, b.property, rfl⟩⟩
  have hfc : Continuous f :=
    Continuous.subtype_mk (hqc.comp continuous_subtype_val)
      (fun b => ⟨↑b, b.property, rfl⟩)
  have hfbij : Function.Bijective f := by
    constructor
    · intro b1 b2 h
      have hval : q ↑b1 = q ↑b2 := congrArg Subtype.val h
      have hinj : b1.val = b2.val :=
        injOn_protected E q B hq hB b1.property b2.property hval
      exact Subtype.ext hinj
    · rintro ⟨y, b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
  let e : B ≃ (q '' B) := Equiv.ofBijective f hfbij
  have hec : Continuous ⇑e := hfc
  refine ⟨Continuous.homeoOfEquivCompactToT2 hec, ?_⟩
  intro b
  rfl

end DS044ProtectedNullQuotient
#print axioms DS044ProtectedNullQuotient.fiber_singleton_of_mem_protected
#print axioms DS044ProtectedNullQuotient.preimage_image_protected
#print axioms DS044ProtectedNullQuotient.injOn_protected
#print axioms DS044ProtectedNullQuotient.nontrivial_fiber_disjoint_protected
#print axioms DS044ProtectedNullQuotient.exists_protected_homeomorph
