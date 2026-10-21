import NativeDistinctFamilyTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeDistinctFamily
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open NativeDistinctTargets NativeDistinctShift NativeDistinctCountable NativeDistinctFamilyTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

structure PointPacket (D₀ : OriginalMorseData U g f₀ f₁) (p : criticalSet g) where
  ε : ℝ
  O : Set (CappedCylinder (U:Set P))
  h : CappedCylinder (U:Set P)→ℝ
  data : OriginalMorseData U h f₀ f₁
  K : Set (CappedCylinder (U:Set P))
  result : ShiftResult D₀ p.val O (1/2) ε h data K
  centre : p.val∈K

section RecursiveConstruction
variable (D₀ : OriginalMorseData U g f₀ f₁) [Encodable (criticalSet g)]

/-- Each stage has only finitely many earlier encoded critical points.
Previous supports contain no other old critical point, so the new centre is
in their open complement even when old critical heights coincide. -/
theorem exists_next_packet (p : criticalSet g)
    (prev : ∀ q : criticalSet g,Encodable.encode q<Encodable.encode p→PointPacket D₀ q) :
    ∃ A : PointPacket D₀ p,∀ q hq,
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
  let B : Set ℝ := insert 0 ((fun j : J=>(prev j.val j.property).h j.val.val-g p.val) '' univ)
  have hB : B.Finite := ((Set.finite_univ (α:=J)).image _).insert 0
  have hev := eventually_supported_shift D₀ p.val p.property O hL.isClosed.isOpen_compl hpO (1/2) (by norm_num)
  obtain ⟨ε,⟨h,Dh,K,R⟩,havoid⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_avoid_finite hB)).exists
  have hε : ε≠0 := fun he=>havoid (Or.inl he)
  have hpK : p.val∈K := by
    by_contra hn
    have he := R.outside hn
    rw [R.value] at he
    exact hε (by linarith)
  refine ⟨⟨ε,O,h,Dh,K,R,hpK⟩,?_⟩
  intro q hq
  refine ⟨Set.disjoint_left.mpr ?_,?_⟩
  · intro x hx hxq
    exact (R.subset hx) (mem_iUnion.mpr ⟨⟨q,hq⟩,hxq⟩)
  · intro he
    change h p.val=(prev q hq).h q.val at he
    apply havoid
    exact Or.inr ⟨⟨q,hq⟩,mem_univ _,by dsimp;rw [R.value] at he;linarith⟩

def nextPacket (p : criticalSet g)
    (prev : ∀ q : criticalSet g,Encodable.encode q<Encodable.encode p→PointPacket D₀ q) :
    PointPacket D₀ p := (exists_next_packet D₀ p prev).choose

theorem nextPacket_spec (p : criticalSet g)
    (prev : ∀ q : criticalSet g,Encodable.encode q<Encodable.encode p→PointPacket D₀ q) :
    ∀ q hq,Disjoint (nextPacket D₀ p prev).K (prev q hq).K ∧
      (nextPacket D₀ p prev).h p.val≠(prev q hq).h q.val :=
  (exists_next_packet D₀ p prev).choose_spec

/-- Actual well-founded choice on the encoded countable critical set.
It also works for finite or empty critical sets; no enumeration surjectivity
or infinitude is assumed. -/
def packets : ∀ p : criticalSet g,PointPacket D₀ p :=
  (measure (fun p : criticalSet g=>Encodable.encode p)).wf.fix (nextPacket D₀)

theorem packets_eq (p : criticalSet g) :
    packets D₀ p=nextPacket D₀ p (fun q _=>packets D₀ q) :=
  WellFounded.fix_eq _ _ p

theorem packets_prior (p q : criticalSet g) (hq : Encodable.encode q<Encodable.encode p) :
    Disjoint (packets D₀ p).K (packets D₀ q).K ∧
      (packets D₀ p).h p.val≠(packets D₀ q).h q.val := by
  have H := nextPacket_spec D₀ p (fun q _=>packets D₀ q) q hq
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

/-- Local finiteness is supplied by support HEIGHT containment, not by a
false disjointness assertion for numerical windows with coincident heights. -/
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

/-- TRUE CP2: actual original-data spatial family, including disjoint
compact interior supports, local finiteness, and pairwise distinct NEW values. -/
theorem nativeSpatialFamilyTarget_holds :
    nativeSpatialFamilyTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀
  letI : Encodable (criticalSet g) := (critical_countable D₀).toEncodable
  refine ⟨{
    h := fun p=>(packets D₀ p).h
    data := fun p=>(packets D₀ p).data
    K := fun p=>(packets D₀ p).K
    compact := fun p=>(packets D₀ p).result.compact
    interior := fun p=>(packets D₀ p).result.interior
    band := ?_
    centre := fun p=>(packets D₀ p).centre
    unique := fun p=>(packets D₀ p).result.unique
    outside := fun p=>(packets D₀ p).result.outside
    preserved := fun p=>(packets D₀ p).result.preserved
    small := fun p=>(packets D₀ p).result.small
    disjoint := packets_disjoint D₀
    locallyFinite := packets_locally_finite D₀
    values := packets_values D₀ }⟩
  intro p x hx
  have hh := (packets D₀ p).result.band hx
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

#print axioms nativeSpatialFamilyTarget_holds
end Poincare4D.NativeDistinctFamily
