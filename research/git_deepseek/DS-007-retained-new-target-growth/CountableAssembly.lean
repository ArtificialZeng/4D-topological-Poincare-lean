import LocallyFiniteComposition
import TwoStep

/-! # Countable tube assembly (handle structure, escaping hypothesis explicit)

If the stage moves `H n` have pairwise disjoint locally finite supports, each engulfs its ORIGINAL
target into the old chart's interior (`j n '' K n.space ⊆ H n '' (r.F '' {0<q.1})`), the targets
are separated from the *other* stages' supports (the handle structure), and every stage fixes a
set `C`, then the pointwise composition `G` is a homeomorphism, fixes `C`, and puts **every**
original target image into the interior `(r.ambientExtend G).F '' {0<q.1}` of the final chart.
The composite's support is exactly the union of the stage supports.

This is the countable assembly's composition side; the geometric *escaping* content is the
explicit hypotheses (disjoint locally finite supports + target separation).  No compact-support
conclusion is claimed (the union of infinitely many supports need not have compact closure). -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily
open SupportComposition


namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **General index form**: the retained-target assembly for an arbitrary index type (the proof
never uses countability). -/
theorem exists_retained_growth_of_index (ι : Type*) (r : RegularRayChart M 3)
    (C : Set M)
    (H : ι → M ≃ₜ M)
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun n => support (H n))
    (j : ι → EuclideanSpace ℝ (Fin 4) → M)
    (K : ι → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (hengulf : ∀ n, j n '' (K n).space ⊆ H n '' (r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}))
    (hsep : ∀ n i, i ≠ n → ∀ y ∈ j n '' (K n).space, y ∉ support (H i))
    (hfixC : ∀ n x, x ∈ C → H n x = x) :
    ∃ G : M ≃ₜ M,
      (∀ x ∈ C, G x = x) ∧
      (⋃ n, j n '' (K n).space) ⊆ (r.ambientExtend G).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      support G = ⋃ n, support (H n) := by
  let G : M ≃ₜ M := supportHomeomorph hdisj hlf
  have hfixG : ∀ x ∈ C, G x = x := supportHomeomorph_apply_of_forall_fixed hdisj hlf hfixC
  have hsupp : support G = ⋃ n, support (H n) := support_supportHomeomorph hdisj hlf
  refine ⟨G, hfixG, ?_, hsupp⟩
  intro y hy
  obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hy
  obtain ⟨z, hz, hzy⟩ := hengulf n hyn
  obtain ⟨q, hq, hqz⟩ := hz
  by_cases hmem : r.F q ∈ support (H n)
  · refine ⟨q, hq, ?_⟩
    have hval : H n (r.F q) = y := by
      rw [hqz]
      exact hzy
    have hchart : (r.ambientExtend G).F q = G (r.F q) := rfl
    have hGapply : G (r.F q) = H n (r.F q) := supportHomeomorph_apply hdisj hlf hmem
    rw [hchart, hGapply, hval]
  · have hfixq : H n (r.F q) = r.F q := not_not.mp hmem
    have hval : H n (r.F q) = y := by
      rw [hqz]
      exact hzy
    have hyz : y = H n (r.F q) := hval.symm
    have hyfix : H n y = y := by
      calc H n y = H n (H n (r.F q)) := congrArg (H n) hyz
        _ = H n (r.F q) := congrArg (H n) hfixq
        _ = y := hval
    have hnot : ∀ i, y ∉ support (H i) := by
      intro i hi
      by_cases hin : i = n
      · subst hin
        exact hi hyfix
      · exact hsep n i hin y hyn hi
    refine ⟨q, hq, ?_⟩
    have hry : r.F q = y := hfixq.symm.trans hyz.symm
    have hnot' : ∀ i, r.F q ∉ support (H i) := fun i => by
      rw [hry]
      exact hnot i
    have hchart : (r.ambientExtend G).F q = G (r.F q) := rfl
    have hGapply : G (r.F q) = r.F q := supportHomeomorph_apply_of_notMem hdisj hlf hnot'
    rw [hchart, hGapply]
    exact hfixq.symm.trans hval



variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **Countable retained-target assembly** (composition side, escaping hypothesis explicit). -/
theorem exists_countable_retained_growth (r : RegularRayChart M 3)
    (C : Set M)
    (H : ℕ → M ≃ₜ M)
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun n => support (H n))
    (j : ℕ → EuclideanSpace ℝ (Fin 4) → M)
    (K : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (hengulf : ∀ n, j n '' (K n).space ⊆ H n '' (r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}))
    (hsep : ∀ n i, i ≠ n → ∀ y ∈ j n '' (K n).space, y ∉ support (H i))
    (hfixC : ∀ n x, x ∈ C → H n x = x) :
    ∃ G : M ≃ₜ M,
      (∀ x ∈ C, G x = x) ∧
      (⋃ n, j n '' (K n).space) ⊆ (r.ambientExtend G).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      support G = ⋃ n, support (H n) := by
  let G : M ≃ₜ M := supportHomeomorph hdisj hlf
  have hG_eq : G = supportHomeomorph hdisj hlf := rfl
  have hfixG : ∀ x ∈ C, G x = x := supportHomeomorph_apply_of_forall_fixed hdisj hlf hfixC
  have hsupp : support G = ⋃ n, support (H n) := support_supportHomeomorph hdisj hlf
  refine ⟨G, hfixG, ?_, hsupp⟩
  intro y hy
  obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hy
  obtain ⟨z, hz, hzy⟩ := hengulf n hyn
  obtain ⟨q, hq, hqz⟩ := hz
  by_cases hmem : r.F q ∈ support (H n)
  · -- the preimage is moved by stage n, so `G z = H n z = y`
    refine ⟨q, hq, ?_⟩
    have hval : H n (r.F q) = y := by
      rw [hqz]
      exact hzy
    have hchart : (r.ambientExtend G).F q = G (r.F q) := rfl
    have hGapply : G (r.F q) = H n (r.F q) := supportHomeomorph_apply hdisj hlf hmem
    rw [hchart, hGapply, hval]
  · -- stage n fixes the point, and the other stages are separated from `y`
    have hfixq : H n (r.F q) = r.F q := not_not.mp hmem
    have hval : H n (r.F q) = y := by
      rw [hqz]
      exact hzy
    have hyz : y = H n (r.F q) := hval.symm
    have hyfix : H n y = y := by
      calc H n y = H n (H n (r.F q)) := congrArg (H n) hyz
        _ = H n (r.F q) := congrArg (H n) hfixq
        _ = y := hval
    have hnot : ∀ i, y ∉ support (H i) := by
      intro i hi
      by_cases hin : i = n
      · subst hin
        exact hi hyfix
      · exact hsep n i hin y hyn hi
    refine ⟨q, hq, ?_⟩
    have hchart : (r.ambientExtend G).F q = G (r.F q) := rfl
    have hry : r.F q = y := hfixq.symm.trans hyz.symm
    have hnot' : ∀ i, r.F q ∉ support (H i) := fun i => by
      rw [hry]
      exact hnot i
    have hGapply : G (r.F q) = r.F q := supportHomeomorph_apply_of_notMem hdisj hlf hnot'
    rw [hchart, hGapply]
    exact hfixq.symm.trans hval

end DSInteriorGrowth

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **Countable assembly from a handle structure**: if each stage is supported inside its own
handle `D n`, the handles are pairwise disjoint, and each target lies in its own handle, then the
separation hypothesis of `exists_countable_retained_growth` is automatic. -/
theorem exists_countable_retained_growth_of_handles (r : RegularRayChart M 3)
    (C : Set M)
    (H : ℕ → M ≃ₜ M)
    (D : ℕ → Set M)
    (hDdisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun n => support (H n))
    (hsupp : ∀ n, support (H n) ⊆ D n)
    (j : ℕ → EuclideanSpace ℝ (Fin 4) → M)
    (K : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (hjD : ∀ n, j n '' (K n).space ⊆ D n)
    (hengulf : ∀ n, j n '' (K n).space ⊆ H n '' (r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}))
    (hfixC : ∀ n x, x ∈ C → H n x = x) :
    ∃ G : M ≃ₜ M,
      (∀ x ∈ C, G x = x) ∧
      (⋃ n, j n '' (K n).space) ⊆ (r.ambientExtend G).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      support G = ⋃ n, support (H n) := by
  have hsep : ∀ n i, i ≠ n → ∀ y ∈ j n '' (K n).space, y ∉ support (H i) := by
    intro n i hne y hy hmem
    have hyD : y ∈ D n := hjD n hy
    have hyDi : y ∈ D i := hsupp i hmem
    exact (Set.disjoint_left.mp (hDdisj hne) hyDi) hyD
  exact exists_countable_retained_growth r C H hdisj hlf j K hengulf hsep hfixC

end DSInteriorGrowth

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- **Assembly from the increasing-protection mechanism**: if every stage fixes all *other*
stages' target images (the finite-n's protection carried to the countable setting), then the
separation hypothesis is automatic. -/
theorem exists_retained_growth_of_index_of_fixes (ι : Type*) (r : RegularRayChart M 3)
    (C : Set M)
    (H : ι → M ≃ₜ M)
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun n => support (H n))
    (j : ι → EuclideanSpace ℝ (Fin 4) → M)
    (K : ι → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (hengulf : ∀ n, j n '' (K n).space ⊆ H n '' (r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}))
    (hprot : ∀ n i, i ≠ n → ∀ y ∈ j n '' (K n).space, H i y = y)
    (hfixC : ∀ n x, x ∈ C → H n x = x) :
    ∃ G : M ≃ₜ M,
      (∀ x ∈ C, G x = x) ∧
      (⋃ n, j n '' (K n).space) ⊆ (r.ambientExtend G).F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1} ∧
      support G = ⋃ n, support (H n) := by
  have hsep : ∀ n i, i ≠ n → ∀ y ∈ j n '' (K n).space, y ∉ support (H i) := by
    intro n i hne y hy hmem
    exact hmem (hprot n i hne y hy)
  exact exists_retained_growth_of_index ι r C H hdisj hlf j K hengulf hsep hfixC

end DSInteriorGrowth
