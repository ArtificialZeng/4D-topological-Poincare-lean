/- Provenance: a local port of NativeDistinctFamily's constructor/encoded
recursion, adding only finite end-value avoidance. The sealed PointPacket,
countability and all spatial assembly/preservation theory are reused. -/
import NativeBoundaryShift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeBoundaryFamily
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets NativeDistinctCountable NativeDistinctFamilyTargets NativeDistinctFamily
open NativeBoundaryTargets NativeBoundaryShift
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

structure BoundaryPacket (D₀ : OriginalMorseData U g f₀ f₁) (p : criticalSet g)
    extends PointPacket D₀ p where
  noEnd : h p.val∉endValues f₀ f₁

section RecursiveConstruction
variable (D₀ : OriginalMorseData U g f₀ f₁) [Encodable (criticalSet g)]

/-- Only the necessary constructor is strengthened: add the finite set
of original end-event values in the actual local new-value band. -/
theorem exists_next (p : criticalSet g)
    (prev : ∀ q : criticalSet g,Encodable.encode q<Encodable.encode p→BoundaryPacket D₀ q) :
    ∃ A : BoundaryPacket D₀ p,∀ q hq,
      Disjoint A.K (prev q hq).K ∧ A.h p.val≠(prev q hq).h q.val := by
  let J := {q : criticalSet g // Encodable.encode q<Encodable.encode p}
  have hfin : {q : criticalSet g | Encodable.encode q<Encodable.encode p}.Finite :=
    (Set.finite_lt_nat (Encodable.encode p)).preimage (fun q hq r hr he=>Encodable.encode_injective he)
  letI : Fintype J := hfin.fintype
  let L : J→Set (CappedCylinder (U:Set P)) := fun j=>(prev j.val j.property).K
  have hL : IsCompact (⋃ j : J,L j) := isCompact_iUnion fun j=>(prev j.val j.property).result.compact
  let O := (⋃ j : J,L j)ᶜ
  have hpO : p.val∈O := by
    intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have he : p.val=j.val.val := (prev j.val j.property).result.unique p.val hj p.property
    have he' : p=j.val := Subtype.ext he
    have hh := j.property
    rw [←he'] at hh
    exact Nat.lt_irrefl _ hh
  let F : Set ℝ := ((fun j : J=>(prev j.val j.property).h j.val.val) '' univ) ∪
    (endValues f₀ f₁∩Icc (g p.val-1/4) (g p.val+1/4))
  have hF : F.Finite := ((Set.finite_univ (α:=J)).image _).union
    (endValues_finite_band D₀ _ _)
  obtain ⟨A,hAO,hband,havoid⟩ := nativeFiniteForbiddenShiftTarget_holds D₀ p O
    hL.isClosed.isOpen_compl hpO F hF
  have hnoEnd : A.h p.val∉endValues f₀ f₁ := by
    intro he
    exact havoid (Or.inr ⟨he,Ioo_subset_Icc_self hband⟩)
  refine ⟨{toPointPacket:=A,noEnd:=hnoEnd},?_⟩
  intro q hq
  refine ⟨Set.disjoint_left.mpr ?_,?_⟩
  · intro x hx hxq
    exact (hAO hx) (mem_iUnion.mpr ⟨⟨q,hq⟩,hxq⟩)
  · intro he
    change A.h p.val=(prev q hq).h q.val at he
    exact havoid (Or.inl ⟨⟨q,hq⟩,mem_univ _,he.symm⟩)

def next (p : criticalSet g)
    (prev : ∀ q : criticalSet g,Encodable.encode q<Encodable.encode p→BoundaryPacket D₀ q) :
    BoundaryPacket D₀ p := (exists_next D₀ p prev).choose

theorem next_spec (p : criticalSet g)
    (prev : ∀ q : criticalSet g,Encodable.encode q<Encodable.encode p→BoundaryPacket D₀ q) :
    ∀ q hq,Disjoint (next D₀ p prev).K (prev q hq).K ∧
      (next D₀ p prev).h p.val≠(prev q hq).h q.val := (exists_next D₀ p prev).choose_spec

def packets : ∀ p : criticalSet g,BoundaryPacket D₀ p :=
  (measure (fun p : criticalSet g=>Encodable.encode p)).wf.fix (next D₀)

theorem packets_eq (p : criticalSet g) : packets D₀ p=next D₀ p (fun q _=>packets D₀ q) :=
  WellFounded.fix_eq _ _ p

theorem packets_prior (p q : criticalSet g) (hq : Encodable.encode q<Encodable.encode p) :
    Disjoint (packets D₀ p).K (packets D₀ q).K ∧
      (packets D₀ p).h p.val≠(packets D₀ q).h q.val := by
  have H := next_spec D₀ p (fun q _=>packets D₀ q) q hq
  rw [←packets_eq D₀ p] at H
  exact H

theorem packets_disjoint : Pairwise (fun p q=>Disjoint (packets D₀ p).K (packets D₀ q).K) := by
  intro p q hpq
  have hne : Encodable.encode p≠Encodable.encode q := fun he=>hpq (Encodable.encode_injective he)
  rcases lt_or_gt_of_ne hne with he | he
  · exact (packets_prior D₀ q p he).1.symm
  · exact (packets_prior D₀ p q he).1

theorem packets_values : Injective (fun p : criticalSet g=>(packets D₀ p).h p.val) := by
  intro p q he
  by_contra hpq
  have hne : Encodable.encode p≠Encodable.encode q := fun he=>hpq (Encodable.encode_injective he)
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact (packets_prior D₀ q p hh).2 he.symm
  · exact (packets_prior D₀ p q hh).2 he

theorem packets_locally_finite : LocallyFinite (fun p : criticalSet g=>(packets D₀ p).K) := by
  intro x
  let O := g ⁻¹' Iio (g x+1)
  refine ⟨O,(isOpen_Iio.preimage D₀.smooth.continuous).mem_nhds (by change g x<g x+1;linarith),?_⟩
  apply (critical_indices_finite_below D₀ (g x+2)).subset
  rintro p ⟨y,hy,hyO⟩
  have hb := (packets D₀ p).result.band hy
  have hh : g y<g x+1 := hyO
  change g p.val≤g x+2
  linarith [hb.1]
end RecursiveConstruction

/-- Actual internally constructed family, ready for the SAME sealed spatial
assembly and OriginalMorseData helpers. No h-output certificate is an input. -/
theorem exists_separated_family (D₀ : OriginalMorseData U g f₀ f₁) :
    ∃ A : SpatialFamily D₀,∀ p,A.h p p.val∉endValues f₀ f₁ := by
  letI : Encodable (criticalSet g) := (critical_countable D₀).toEncodable
  let A : SpatialFamily D₀ := {
    h := fun p=>(packets D₀ p).h
    data := fun p=>(packets D₀ p).data
    K := fun p=>(packets D₀ p).K
    compact := fun p=>(packets D₀ p).result.compact
    interior := fun p=>(packets D₀ p).result.interior
    band := by
      intro p x hx
      have H := (packets D₀ p).result.band hx
      exact ⟨by linarith [H.1],by linarith [H.2]⟩
    centre := fun p=>(packets D₀ p).centre
    unique := fun p=>(packets D₀ p).result.unique
    outside := fun p=>(packets D₀ p).result.outside
    preserved := fun p=>(packets D₀ p).result.preserved
    small := fun p=>(packets D₀ p).result.small
    disjoint := packets_disjoint D₀
    locallyFinite := packets_locally_finite D₀
    values := packets_values D₀ }
  exact ⟨A,fun p=>(packets D₀ p).noEnd⟩

#print axioms exists_separated_family
end Poincare4D.NativeBoundaryFamily
