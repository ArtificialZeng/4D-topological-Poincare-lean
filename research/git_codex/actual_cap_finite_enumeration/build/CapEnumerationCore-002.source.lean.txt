import CapEnumerationTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCapFiniteEnumeration
open Set Function Topology DifferentialGeometry.Topology
open ActualCompressionCapPairing

/-- Actual source-coordinate injectivity on the closed lower hemisphere,
proved from the original sphere equation and the negative height branch. -/
lemma capCoord_injOn_lower :
    InjOn CompressionSphere.capCoord {q : CellBoundary 3 | CompressionSphere.sh q ≤ -1/2} := by
  intro p hp q hq he
  have hc : (2 / Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  have hxy : CompressionSphere.sxy p = CompressionSphere.sxy q :=
    (smul_right_injective ℂ hc) he
  have hx : CompressionSphere.sx p = CompressionSphere.sx q := congrArg Complex.re hxy
  have hy : CompressionSphere.sy p = CompressionSphere.sy q := congrArg Complex.im hxy
  have hp2 := CompressionSphere.sphere_eq p
  have hq2 := CompressionSphere.sphere_eq q
  have hh2 : CompressionSphere.sh p ^ 2 = CompressionSphere.sh q ^ 2 := by
    rw [hx,hy] at hp2
    linarith
  have hh : CompressionSphere.sh p = CompressionSphere.sh q := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hh2 with h|h
    · exact h
    · have hp' : CompressionSphere.sh p ≤ -1/2 := hp
      have hq' : CompressionSphere.sh q ≤ -1/2 := hq
      linarith
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hh

lemma lower_finite_of_disk_hits {X Y : Type} (S : CellBoundary 3 → X) (F : Y → X)
    (d : ℂ → X) (ε : ℝ)
    (hcap : ∀ q ∈ lowerCore ε, S q = d (CompressionSphere.capCoord q))
    (hfinite : {z : ℂ | ‖z‖ ≤ 1-ε/2 ∧ d z ∈ range F}.Finite) :
    {q | q ∈ lowerCore ε ∧ S q ∈ range F}.Finite := by
  apply Set.Finite.of_injOn (f := CompressionSphere.capCoord) ?_ ?_ hfinite
  · intro q hq
    exact ⟨hq.1.2, (hcap q hq.1) ▸ hq.2⟩
  · intro p hp q hq he
    exact capCoord_injOn_lower hp.1.1 hq.1.1 he

lemma lower_upper_disjoint (ε : ℝ) : Disjoint (lowerCore ε) (upperCore ε) := by
  apply disjoint_left.mpr
  intro q hqL hqU
  have ha := hqL.1
  have hb := hqU.1
  linarith

lemma paired_map_injective {ι : Type} {ε : ℝ} (a : ι → CellBoundary 3)
    (ha : Injective a) (hl : ∀ i, a i ∈ lowerCore ε) :
    Injective (Sum.elim a (fun i => capReflect (a i))) := by
  intro v w he
  rcases v with i|i <;> rcases w with j|j
  · exact congrArg Sum.inl (ha he)
  · have hu := (reflect_lower_iff ε (a j)).mp (hl j)
    change a i = capReflect (a j) at he
    have hi := hl i
    rw [he] at hi
    exact False.elim ((disjoint_left.mp (lower_upper_disjoint ε)) hi hu)
  · have hu := (reflect_lower_iff ε (a i)).mp (hl i)
    change capReflect (a i) = a j at he
    rw [he] at hu
    exact False.elim ((disjoint_left.mp (lower_upper_disjoint ε)) (hl j) hu)
  · change capReflect (a i) = capReflect (a j) at he
    exact congrArg Sum.inr (ha (reflect_involutive.injective he))

set_option maxHeartbeats 800000 in
theorem capFiniteEnumerationTarget_holds : capFiniteEnumerationTarget := by
  classical
  intro X Y _ _ S F ε p0 _hε _hεsmall hp0 hS hnoncap hfinite
  let L : Set (CellBoundary 3) := {q | q ∈ lowerCore ε ∧ S q ∈ range F}
  let : Fintype L := hfinite.fintype
  let n := Fintype.card L
  let b : Fin n ≃ L := (Fintype.equivFin L).symm
  let a : Fin n → CellBoundary 3 := fun i => (b i).val
  let e : Fin n ⊕ Fin n → CellBoundary 3 := Sum.elim a (fun i => capReflect (a i))
  have ha : Injective a := by
    intro i j he
    exact b.injective (Subtype.ext he)
  have hl : ∀ i, a i ∈ lowerCore ε := fun i => (b i).property.1
  have hh : ∀ i, S (a i) ∈ range F := fun i => (b i).property.2
  have hmem : ∀ v, e v ∈ lowerCore ε ∪ upperCore ε := by
    intro v
    rcases v with i|i
    · exact Or.inl (hl i)
    · exact Or.inr ((reflect_lower_iff ε (a i)).mp (hl i))
  have he : Injective e := paired_map_injective a ha hl
  have hpoint : p0 ∉ range e := by
    rintro ⟨v,hv⟩
    exact hp0 (hv ▸ hmem v)
  have henum : S ⁻¹' range F = insert p0 (range e) := by
    ext q
    constructor
    · intro hq
      change S q ∈ range F at hq
      by_cases hqc : q ∈ lowerCore ε ∪ upperCore ε
      · rcases hqc with hL|hU
        · obtain ⟨i,hi⟩ := b.surjective ⟨q,hL,hq⟩
          exact Or.inr ⟨Sum.inl i, congrArg Subtype.val hi⟩
        · have hL : capReflect q ∈ lowerCore ε :=
            (reflect_lower_iff ε (capReflect q)).mpr (by simpa only [reflect_involutive q] using hU)
          have hhit : S (capReflect q) ∈ range F := by
            rw [hS q (Or.inr hU)]
            exact hq
          obtain ⟨i,hi⟩ := b.surjective ⟨capReflect q,hL,hhit⟩
          have hai : a i = capReflect q := congrArg Subtype.val hi
          refine Or.inr ⟨Sum.inr i,?_⟩
          change capReflect (a i) = q
          rw [hai,reflect_involutive q]
      · exact Or.inl ((hnoncap q hqc).mp hq)
    · rintro (hqp|⟨v,rfl⟩)
      · subst q
        exact (hnoncap p0 hp0).mpr rfl
      · rcases v with i|i
        · exact hh i
        · change S (capReflect (a i)) ∈ range F
          rw [hS (a i) (Or.inl (hl i))]
          exact hh i
  exact ⟨n,e,he,hl,(fun _ => rfl),(fun i => hS (a i) (Or.inl (hl i))),hpoint,henum⟩

theorem capDiskFinitenessTarget_holds : capDiskFinitenessTarget := by
  refine ⟨capCoord_injOn_lower,?_⟩
  intro X Y _ _ S F d ε hcap hfinite
  exact lower_finite_of_disk_hits S F d ε hcap hfinite

theorem capDiskEnumerationTarget_holds : capDiskEnumerationTarget := by
  intro X Y _ _ S F d ε p0 hε hεsmall hp0 hS hnoncap hcap hfinite
  exact capFiniteEnumerationTarget_holds X Y S F ε p0 hε hεsmall hp0 hS hnoncap
    (lower_finite_of_disk_hits S F d ε hcap hfinite)

end Poincare4D.ActualCapFiniteEnumeration
#print axioms Poincare4D.ActualCapFiniteEnumeration.capFiniteEnumerationTarget_holds
#print axioms Poincare4D.ActualCapFiniteEnumeration.capDiskFinitenessTarget_holds
#print axioms Poincare4D.ActualCapFiniteEnumeration.capDiskEnumerationTarget_holds
