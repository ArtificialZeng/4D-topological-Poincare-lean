import BandPreservation

/-! Formal transport of a sphere `CappedLayer` along embeddings commuting with the map,
and the homeomorphism between two quotient maps with the same fibres. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaCappedLayers
open Poincare4D.BetaLocalization

/-- Transport a sphere capped layer to a layer of g, along embeddings js, jt with
jt ∘ g = F ∘ js, matching the band and its saturated source layer. -/
def capTransport {X Y : Type} [MetricSpace X] [MetricSpace Y] (g : C(X,Y)) (B W : Set Y)
    (A : Set X) (F : C(DiagramSphere,DiagramSphere)) (L W' A' : Set DiagramSphere)
    (d : CappedLayer F L W' A') (js : X → DiagramSphere) (hjs : IsEmbedding js)
    (jt : Y → DiagramSphere) (hjt : IsEmbedding jt) (hcomm : ∀ x, jt (g x) = F (js x))
    (himgt : jt '' B = L) (himgs : js '' (g ⁻¹' B) = F ⁻¹' L)
    (hprot : ∀ x, g x ∈ B → x ∈ A ∨ g x ∈ W → js x ∈ A' ∨ F (js x) ∈ W') :
    CappedLayer g B W A :=
  let es : ↥(g ⁻¹' B) ≃ₜ ↥(F ⁻¹' L) :=
    (hjs.homeomorphImage _).trans (Homeomorph.setCongr himgs)
  let et : ↥B ≃ₜ ↥L := (hjt.homeomorphImage B).trans (Homeomorph.setCongr himgt)
  have hes : ∀ x, (es x : DiagramSphere) = js x := fun _ => rfl
  have het : ∀ y, (et y : DiagramSphere) = jt y := fun _ => rfl
  { F := d.F
    L := d.L
    source := es.trans d.source
    target := et.trans d.target
    f := d.f
    surjective := d.surjective
    saturated := d.saturated
    commute := by
      intro x
      have hx : et (B.restrictPreimage g x) = L.restrictPreimage F (es x) := by
        apply Subtype.ext
        rw [het]
        exact (hcomm x).trans (congrArg F (hes x).symm)
      change (d.target (et (B.restrictPreimage g x)) : DiagramSphere) = d.f (d.source (es x))
      rw [hx]
      exact d.commute (es x)
    C := d.C
    closed := d.closed
    regular := d.regular
    caps := d.caps
    protects := by
      intro x hx
      apply d.protects (es x)
      rw [hes]
      exact hprot x x.2 hx
    finite_large := d.finite_large
    nowhere_dense := d.nowhere_dense }

/-- Two quotient maps with the same fibres have homeomorphic targets. -/
theorem quotient_homeomorph {P Q R : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] (g : P → Q) (hg : IsQuotientMap g) (h : P → R) (hh : IsQuotientMap h)
    (hfib : ∀ x y, g x = g y ↔ h x = h y) : ∃ e : Q ≃ₜ R, ∀ x, e (g x) = h x := by
  let G : C(P,Q) := ⟨g,hg.continuous⟩
  let H : C(P,R) := ⟨h,hh.continuous⟩
  have hG : IsQuotientMap G := hg
  have hH : IsQuotientMap H := hh
  have f1 : Function.FactorsThrough H G := fun a b hab => (hfib a b).1 hab
  have f2 : Function.FactorsThrough G H := fun a b hab => (hfib a b).2 hab
  let φ := hG.lift H f1
  let ψ := hH.lift G f2
  have hφ : ∀ x, φ (g x) = h x := fun x => DFunLike.congr_fun (hG.lift_comp H f1) x
  have hψ : ∀ x, ψ (h x) = g x := fun x => DFunLike.congr_fun (hH.lift_comp G f2) x
  have l1 : Function.LeftInverse ψ φ := by
    intro y
    obtain ⟨x,rfl⟩ := hg.surjective y
    rw [hφ,hψ]
  have l2 : Function.RightInverse ψ φ := by
    intro y
    obtain ⟨x,rfl⟩ := hh.surjective y
    rw [hψ,hφ]
  let e0 : Q ≃ R := ⟨φ,ψ,l1,l2⟩
  exact ⟨⟨e0,φ.continuous,ψ.continuous⟩,hφ⟩

/-- A quotient map restricted to the complement of a one-point fibre. -/
theorem punctured_quotient {S T : Type} [TopologicalSpace S] [TopologicalSpace T] [T1Space T]
    (F : S → T) (hF : IsQuotientMap F) (ps : S) (pt : T) (hfib : F ⁻¹' {pt}ᶜ = {ps}ᶜ) :
    IsQuotientMap (fun z : ↥({ps}ᶜ : Set S) =>
      (⟨F z, (hfib.symm ▸ z.2 : (z : S) ∈ F ⁻¹' {pt}ᶜ)⟩ : ↥({pt}ᶜ : Set T))) :=
  (hF.restrictPreimage_isOpen isOpen_compl_singleton).comp
    (Homeomorph.setCongr hfib.symm).isQuotientMap

/-- The interior map of the same-collar splice is a quotient map. -/
theorem interiorMap_quotient {X Y : Type} [MetricSpace X] [MetricSpace Y] (q : C(X,Y))
    (U : Set X) (hc : InteriorConditions q U) : IsQuotientMap (interiorMap q U) :=
  ((hc.proper.isClosedMap.isQuotientMap q.continuous hc.surjective).restrictPreimage_isOpen
    hc.open_target).comp (Homeomorph.setCongr hc.saturated.symm).isQuotientMap
end Poincare4D.BetaCappedLayers
