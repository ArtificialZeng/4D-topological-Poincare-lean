import H2FCompareR2
import H345Joint

/-! Global acyclicity and the unfiltered comparison contradict survival of a
degree-two characteristic column in any further relative quotient. -/
noncomputable section
set_option autoImplicit false
open Set CategoryTheory Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H345.R2

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2F H3
open CompactTriadInterface (Foot)
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] {U : Opens P}

private theorem normalization_not_boundary_aux
    {e : C(CompactTriadInterface.Handle 2,W U)}
    {o : integralRelativeHomology 2 (Foot 2)} {v : (relativeComplexR4 U).X 2}
    (N : OrientedCellNormalizationR2 2 e o v)
    (g₀ : relativeComplexR4 U ⟶ integralRelativeChains (topFace U))
    (hp : ((integralRelativeChainMap (ContinuousMap.id _) N.top_in).f 2).hom
        ((g₀.f 2).hom v) =
      ((integralRelativeChainMap e N.foot_in).f 2).hom
        (((integralRelativeChains (Foot 2)).iCycles 2).hom N.cycle)) :
    ¬ ∃ z, ((relativeComplexR4 U).d 3 2).hom z = v := by
  rintro ⟨z, hz⟩
  let D := integralRelativeChains N.previous
  let f := integralRelativeChainMap e N.foot_in
  let g : relativeComplexR4 U ⟶ D := g₀ ≫ integralRelativeChainMap (ContinuousMap.id _) N.top_in
  change (g.f 2).hom v = (f.f 2).hom (((integralRelativeChains (Foot 2)).iCycles 2).hom N.cycle) at hp
  have hg := congrArg (fun k => k.hom z) (g.comm 3 2)
  change (D.d 3 2).hom ((g.f 3).hom z) =
    (g.f 2).hom (((relativeComplexR4 U).d 3 2).hom z) at hg
  rw [hz, hp] at hg
  have hc := congrArg (fun k => k.hom N.cycle) (HomologicalComplex.cyclesMap_i f 2)
  change (D.iCycles 2).hom ((HomologicalComplex.cyclesMap f 2).hom N.cycle) =
    (f.f 2).hom (((integralRelativeChains (Foot 2)).iCycles 2).hom N.cycle) at hc
  let z' := (g.f 3).hom z
  have hb := congrArg (fun k => k.hom z') (D.toCycles_i 3 2)
  change (D.iCycles 2).hom ((D.toCycles 3 2).hom z') = (D.d 3 2).hom z' at hb
  have he : (HomologicalComplex.cyclesMap f 2).hom N.cycle = (D.toCycles 3 2).hom z' := by
    apply (ModuleCat.mono_iff_injective (D.iCycles 2)).mp inferInstance
    exact hc.trans (hb.trans hg).symm
  have hh := congrArg (fun k => k.hom N.cycle) (HomologicalComplex.homologyπ_naturality f 2)
  change integralRelativeHomologyMap 2 e N.foot_in
    (((integralRelativeChains (Foot 2)).homologyπ 2).hom N.cycle) =
      (D.homologyπ 2).hom ((HomologicalComplex.cyclesMap f 2).hom N.cycle) at hh
  have hzero := congrArg (fun k => k.hom z') (D.toCycles_comp_homologyπ 3 2)
  change (D.homologyπ 2).hom ((D.toCycles 3 2).hom z') = 0 at hzero
  rw [N.orientation_eq, he, hzero] at hh
  exact N.survives hh

/-- The surviving local degree-two column cannot be a global boundary. -/
theorem normalization_not_boundary
    {e : C(CompactTriadInterface.Handle 2,W U)}
    {o : integralRelativeHomology 2 (Foot 2)} {v : (relativeComplexR4 U).X 2}
    (N : OrientedCellNormalizationR2 2 e o v) :
    ¬ ∃ z, ((relativeComplexR4 U).d 3 2).hom z = v :=
  normalization_not_boundary_aux N _ N.projects_to_cell

variable [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

/-- The same column is a boundary by the frozen acyclicity and chain map. -/
theorem compare2_is_boundary (Q : JointExportR4 B) (τ : H3.Handle B.core) (hτ : ¬ τ.is3 1) :
    ∃ z, ((relativeComplexR4 U).d 3 2).hom z = Q.compare2 (Finsupp.single τ 1) := by
  classical
  let c : H3.Handle B.core →₀ ℤ := Finsupp.single τ 1
  have hc : ∀ σ ∈ c.support, ¬ σ.is3 1 := by
    intro σ hσ
    have h : σ = τ := Finset.mem_singleton.mp (Finsupp.support_single_subset hσ)
    exact h.symm ▸ hτ
  obtain ⟨b, hb, _⟩ := Q.cellular.toR3.acyclic c hc
  have he : Q.globalD b = c := by
    ext σ
    rw [Q.globalD_eq]
    unfold tailBoundaryR4 CellularExportR3.chunkInc
    simp only [Nat.mod_eq_of_lt (by decide : 1 < 2), ite_true]
    by_cases hσ : σ.is3 1
    · have hzero : c σ = 0 := by
        by_contra h
        exact hc σ (Finsupp.mem_support_iff.mpr h) hσ
      rw [hzero]
      unfold Finsupp.sum
      apply Finset.sum_eq_zero
      intro t _
      have hn : Q.cellular.toR3.inc t σ = 0 := by
        by_contra h
        exact (Q.cellular.toR3.inc_parity _ _ h).2 hσ
      change b t * Q.cellular.toR3.inc t σ = 0
      rw [hn, mul_zero]
    · exact hb.2 σ hσ
  exact ⟨Q.compare3 b, by simpa only [he] using Q.compare_d b⟩

theorem compare_incompatible_with_two (Q : JointExportR4 B)
    (N : CompareTargetR2 Q) (σ : H3.Handle B.core) (hσ : ¬ σ.is3 1) : False := by
  have h := compare2_is_boundary Q σ hσ
  rcases σ with ⟨i, (j | j) | (j | j)⟩
  · have hi : i % 2 ≠ 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨_,⟨C⟩⟩ := (N i).1.evenThree hi j
    exact normalization_not_boundary C h
  · have hi : i % 2 ≠ 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨_,⟨C⟩⟩ := (N i).2.evenThree hi j
    exact normalization_not_boundary C h
  · have hi : i % 2 = 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨C⟩ := (N i).1.oddTwo hi j
    exact normalization_not_boundary C h
  · have hi : i % 2 = 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨C⟩ := (N i).2.oddTwo hi j
    exact normalization_not_boundary C h

/-- If there are no degree-two handles, uniqueness in acyclicity also
rules out a degree-three handle. Hence both degrees are empty. -/
theorem joint_compare_has_no_handles (Q : JointExportR4 B) (N : CompareTargetR2 Q) :
    IsEmpty (H3.Handle B.core) := by
  classical
  refine ⟨fun σ => ?_⟩
  have hall (τ : H3.Handle B.core) : τ.is3 1 := by
    by_contra ht
    exact compare_incompatible_with_two Q N τ ht
  let K := H3.Handle B.core →₀ ℤ
  let c : K := 0
  let P₀ (b : K) := (∀ τ ∈ b.support, τ.is3 1) ∧
    ∀ τ, ¬ τ.is3 1 → (b.sum fun s n => n * Q.cellular.toR3.inc s τ) = c τ
  have hevery (b : K) : P₀ b :=
    ⟨fun τ _ => hall τ, fun τ h => (h (hall τ)).elim⟩
  obtain ⟨b, _, hu⟩ := Q.cellular.toR3.acyclic c (fun _ h => by simp [c] at h)
  have hs : (Finsupp.single σ 1 : K) = 0 :=
    (hu _ (hevery (Finsupp.single σ 1))).trans (hu _ (hevery 0)).symm
  have hval := congrArg (fun v : K => v σ) hs
  change Finsupp.single σ (1 : ℤ) σ = (0 : H3.Handle B.core →₀ ℤ) σ at hval
  simp at hval

end Poincare4D.H345.R2
