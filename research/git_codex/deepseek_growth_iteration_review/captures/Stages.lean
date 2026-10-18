import Twostep

/-! # DS-006: n-step growth (finite stages)

All targets lie inside the innermost collar; the collars are nested decreasingly.  The
homeomorphism is the composition of the successive growths; the compact support is the union of
their supports.  This is the finite-stage version of the countable assembly. -/

open Set
open scoped Topology
open LashofTubeAssembly.AnchoredFlatChartFamily

namespace DSInteriorGrowth

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [ContractibleSpace M]

/-- All first `n+1` targets lie in the tube of the chart extended by `H`. -/
def AllInTube (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    (K : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)))
    (n : ℕ) (H : M ≃ₜ M) : Prop :=
  ∀ k, k ≤ n → (r.F ∘ ⇑e) '' (K k).space ⊆ (r.ambientExtend H).tube

/-- **n-step growth**: nested decreasing compact collars, every target image inside the
innermost collar `C n`. -/
theorem exists_interior_tube_growth_stages (r : RegularRayChart M 3)
    (e : EuclideanSpace ℝ (Fin 4) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) :
    ∀ (n : ℕ) (C : ℕ → Set M)
      (K : ℕ → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4))),
    (∀ k, IsCompact (C k)) →
    (∀ k, (K k).faces.Finite) →
    (∀ k s, s ∈ (K k).faces → s.card ≤ 2) →
    (∀ k, C (k + 1) ⊆ C k) →
    (C 0 ⊆ r.F '' {q : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < q.1}) →
    (∀ k, k ≤ n → (r.F ∘ ⇑e) '' (K k).space ⊆ C n) →
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C n, H x = x) ∧ AllInTube r e K n H ∧
      IsCompact (closure {x : M | H x ≠ x}) := by
  intro n
  induction n with
  | zero =>
    intro C K hC hK hd hnest hint htarget
    obtain ⟨H, hfix, hKengulf, hcomp⟩ :=
      exists_interior_tube_growth r e (hC 0) hint (K 0) (hK 0) (fun s hs => hd 0 s hs)
    refine ⟨H, hfix, ?_, hcomp⟩
    intro k hk
    interval_cases k
    exact hKengulf
  | succ n ih =>
    intro C K hC hK hd hnest hint htarget
    -- The first n steps, with the innermost collar C n (bigger than C (n+1)).
    have htarget' : ∀ k, k ≤ n → (r.F ∘ ⇑e) '' (K k).space ⊆ C n := by
      intro k hk
      exact (htarget k (Nat.le_trans hk (Nat.le_succ n))).trans (hnest n)
    obtain ⟨H', hfix', hAll', hcomp'⟩ := ih C K hC hK hd hnest hint htarget'
    -- The (n+1)-th collar lies in the interior of the extended chart.
    have hCₙ : C (n + 1) ⊆ C n := hnest n
    have hmono : ∀ l, l ≤ n + 1 → C l ⊆ C 0 := by
      intro l hl
      induction l with
      | zero => exact subset_rfl
      | succ l ihl => exact (hnest l).trans (ihl (Nat.le_of_succ_le hl))
    have hCint' : C (n + 1) ⊆ (r.ambientExtend H').F '' {q | 0 < q.1} := by
      intro x hx
      obtain ⟨q, hq, hqeq⟩ := hint (hmono (n + 1) (Nat.le_refl _) hx)
      refine ⟨q, hq, ?_⟩
      show H' (r.F q) = x
      rw [hqeq]
      exact hfix' x (hCₙ hx)
    obtain ⟨H'', hfix'', hKengulf'', hcomp''⟩ :=
      exists_interior_tube_growth (r.ambientExtend H') e (hC (n + 1)) hCint'
        (K (n + 1)) (hK (n + 1)) (fun s hs => hd (n + 1) s hs)
    let H : M ≃ₜ M := H'.trans H''
    have hfixH : ∀ x ∈ C (n + 1), H x = x := by
      intro x hx
      show H'' (H' x) = x
      rw [hfix' x (hCₙ hx)]
      exact hfix'' x hx
    refine ⟨H, hfixH, ?_, ?_⟩
    · -- all targets enter the final tube
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hlt | heq
      · -- earlier target: in the previous tube, fixed by H'' (image inside C (n+1))
        have hmem : (r.F ∘ ⇑e) '' (K k).space ⊆ (r.ambientExtend H').tube :=
          hAll' k (Nat.lt_succ_iff.mp hlt)
        have hsub : (r.F ∘ ⇑e) '' (K k).space ⊆ C (n + 1) := htarget k hk
        have hfix'' : ∀ y ∈ (r.F ∘ ⇑e) '' (K k).space, H'' y = y :=
          fun y hy => hfix'' y (hsub hy)
        have hfin : (r.ambientExtend H).tube = H'' '' ((r.ambientExtend H').tube) := by
          show ((r.ambientExtend H').ambientExtend H'').tube =
            H'' '' ((r.ambientExtend H').tube)
          rw [RegularRayChart.ambientExtend_tube]
        rw [hfin]
        intro y hy
        exact ⟨y, hmem hy, hfix'' y hy⟩
      · -- the new target
        subst heq
        have hsub : (r.F ∘ ⇑e) '' (K (n + 1)).space ⊆ C (n + 1) := htarget (n + 1) (Nat.le_refl _)
        have hfin : (r.ambientExtend H).tube = H'' '' ((r.ambientExtend H').tube) := by
          show ((r.ambientExtend H').ambientExtend H'').tube =
            H'' '' ((r.ambientExtend H').tube)
          rw [RegularRayChart.ambientExtend_tube]
        rw [hfin]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := hy
        have hyC : (r.F ∘ ⇑e) z ∈ C (n + 1) := hsub ⟨z, hz, rfl⟩
        have hfixH'z : H' ((r.F ∘ ⇑e) z) = (r.F ∘ ⇑e) z := hfix' _ (hCₙ hyC)
        have hmem : ((r.ambientExtend H').F ∘ ⇑e) z ∈
            ((r.ambientExtend H').ambientExtend H'').tube := hKengulf'' ⟨z, hz, rfl⟩
        have heq : ((r.ambientExtend H').F ∘ ⇑e) z = (r.F ∘ ⇑e) z := by
          show H' ((r.F ∘ ⇑e) z) = (r.F ∘ ⇑e) z
          exact hfixH'z
        rw [heq] at hmem
        exact hfin ▸ hmem
    · -- compact support of the composition
      have hsub : {x : M | H x ≠ x} ⊆
          {x : M | H' x ≠ x} ∪ H' ⁻¹' {x : M | H'' x ≠ x} := by
        intro x hx
        change H'' (H' x) ≠ x at hx
        change H' x ≠ x ∨ H'' (H' x) ≠ H' x
        by_cases h1 : H' x = x
        · right
          rw [h1] at hx ⊢
          exact hx
        · exact Or.inl h1
      have hcl : closure {x : M | H x ≠ x} ⊆
          closure {x : M | H' x ≠ x} ∪ H' ⁻¹' closure {x : M | H'' x ≠ x} := by
        refine (closure_mono hsub).trans ?_
        rw [closure_union]
        refine Set.union_subset_union_right _ ?_
        rw [← Homeomorph.preimage_closure H' ({x : M | H'' x ≠ x})]
      exact IsCompact.of_isClosed_subset
        (IsCompact.union hcomp' (IsProperMap.isCompact_preimage H'.isProperMap hcomp''))
        isClosed_closure hcl

end DSInteriorGrowth
