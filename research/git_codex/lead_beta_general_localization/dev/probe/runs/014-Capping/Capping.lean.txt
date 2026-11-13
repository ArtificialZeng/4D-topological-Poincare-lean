import BetaCappedLayer
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaLocalization

/-- A regular marked cut for the SAME sphere map. Its marking is a sphere
homeomorphism, not a recognition of the retained Casson handle. -/
structure BandMarking (q : C(DiagramSphere,DiagramSphere)) (B : Set DiagramSphere) where
  h : DiagramSphere ≃ₜ DiagramSphere
  preserves : q ⁻¹' B = h ⁻¹' B
  seam : ∀ x ∈ frontier (q ⁻¹' B), q x = h x
  regular_boundary : Disjoint (B \ interior B) (SingularValues q)

/-- Replace the exterior of one band by its marked homeomorphism. All
nontrivial fibers of the resulting sphere map are original fibers in that band. -/
theorem cappedLayer_of_marking (q : C(DiagramSphere,DiagramSphere))
    (hs : Function.Surjective q)
    (hn : ∀ δ : ℝ, 0 < δ → (LargeFiberValues q δ).Finite)
    (hND : IsNowhereDense (SingularValues q))
    (B W C : Set DiagramSphere) (A : Set DiagramSphere)
    (hC : IsClosed C) (hreg : Disjoint C (SingularValues q))
    (hA : ∀ x ∈ A, q x ∈ C) (hW : W ⊆ (interior B)ᶜ)
    (d : BandMarking q B) : Nonempty (CappedLayer q B W A) := by
  classical
  let R := q ⁻¹' B
  let p : DiagramSphere → DiagramSphere := R.piecewise q d.h
  have pin (x : DiagramSphere) (hx : x ∈ R) : p x = q x := Set.piecewise_eq_of_mem _ _ _ hx
  have pout (x : DiagramSphere) (hx : x ∉ R) : p x = d.h x := Set.piecewise_eq_of_notMem _ _ _ hx
  have pc : Continuous p := Continuous.piecewise d.seam q.continuous d.h.continuous
  have psat : p ⁻¹' B = R := by
    ext x
    by_cases hx : x ∈ R
    · simp only [mem_preimage,pin x hx]
      exact iff_of_true hx hx
    · have hh : d.h x ∉ B := by change x ∉ d.h ⁻¹' B; rw [← d.preserves]; exact hx
      simp only [mem_preimage,pout x hx,hh,hx]
  have ps : Function.Surjective p := by
    intro y
    by_cases hy : y ∈ B
    · obtain ⟨x,hx⟩ := hs y
      have hxR : x ∈ R := by change q x ∈ B; rwa [hx]
      exact ⟨x,(pin x hxR).trans hx⟩
    · obtain ⟨x,hx⟩ := d.h.surjective y
      have hxR : x ∉ R := by
        rw [show R = d.h ⁻¹' B from d.preserves]
        change d.h x ∉ B
        rwa [hx]
      exact ⟨x,(pout x hxR).trans hx⟩
  have fiber (y : DiagramSphere) (hy : y ∈ B) (x : DiagramSphere) (hx : p x = y) :
      q x = y := by
    have hxR : x ∈ R := by rw [← psat]; change p x ∈ B; rwa [hx]
    rwa [pin x hxR] at hx
  have outside (y : DiagramSphere) (hy : y ∉ B) (x z : DiagramSphere)
      (hx : p x = y) (hz : p z = y) : x = z := by
    have hxR : x ∉ R := by rw [← psat]; change p x ∉ B; rwa [hx]
    have hzR : z ∉ R := by rw [← psat]; change p z ∉ B; rwa [hz]
    apply d.h.injective
    rw [← pout x hxR,← pout z hzR,hx,hz]
  have sing : SingularValues p ⊆ SingularValues q ∩ B := by
    rintro y ⟨x,z,hxz,hx,hz⟩
    have hy : y ∈ B := by
      by_contra hy
      exact hxz (outside y hy x z hx hz)
    exact ⟨⟨x,z,hxz,fiber y hy x hx,fiber y hy z hz⟩,hy⟩
  have null : ∀ δ : ℝ, 0 < δ → (LargeFiberValues p δ).Finite := by
    intro δ hδ
    apply (hn δ hδ).subset
    rintro y ⟨x,z,hx,hz,hd⟩
    have hy : y ∈ B := by
      by_contra hy
      have he := outside y hy x z hx hz
      subst z
      exact hδ.not_ge (by simpa using hd)
    exact ⟨x,z,fiber y hy x hx,fiber y hy z hz,hd⟩
  let Cp := C ∪ (interior B)ᶜ
  have creg : Disjoint Cp (SingularValues p) := by
    apply disjoint_left.mpr
    intro y hy hz
    have hq := sing hz
    rcases hy with hy | hy
    · exact disjoint_left.1 hreg hy hq.1
    · exact disjoint_left.1 d.regular_boundary ⟨hq.2,hy⟩ hq.1
  refine ⟨{
    F := R
    L := B
    source := Homeomorph.refl _
    target := Homeomorph.refl _
    f := ⟨p,pc⟩
    surjective := ps
    saturated := psat
    commute := ?_
    C := Cp
    closed := hC.union isOpen_interior.isClosed_compl
    regular := creg
    caps := ?_
    protects := ?_
    finite_large := null
    nowhere_dense := IsNowhereDense.mono (fun y hy => (sing hy).1) hND }⟩
  · intro x
    exact (pin x x.2).symm
  · intro y hy
    exact Or.inr (fun hi => hy (interior_subset hi))
  · intro x hx
    change p x ∈ Cp
    rw [pin x x.2]
    rcases hx with hx | hx
    · exact Or.inl (hA x hx)
    · exact Or.inr (hW hx)
end Poincare4D.BetaLocalization
