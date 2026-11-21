import I3CRelativeArcCell

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C

open DifferentialGeometry.Topology.IndexOnePartner

variable {n : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin (n+1) → ℝ) H} [IsManifold I ∞ M]
  [I.Boundaryless]
  {f : M → ℝ} {c : ℝ}

/-- Apply supported chart translations over a finite cover. Every step
protects the compact pairs made disjoint by the earlier steps. -/
theorem avoid_compact_periodic_level_region (hn : 2 < n) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hreg : ∀ x, f x = c → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hp : Periodic γ 1) (hl : ∀ t, f (γ t) = c)
    {K A : Set ℝ} (hK : IsCompact K) (hA : IsOpen A) (hKA : K ⊆ A)
    (hAp : ∀ t, t ∈ A ↔ t + 1 ∈ A)
    {k : ℕ} (others : Fin k → ℝ → M) (T : Fin k → Set ℝ)
    (hT : ∀ j, IsCompact (T j))
    (hOthers : ∀ j, ContMDiffOn 𝓘(ℝ) I ∞ (others j) (T j))
    {O : Set (M × M)} (hO : IsOpen O) (hDiag : ∀ x, (x,x) ∈ O) :
    ∃ g : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ g ∧ Periodic g 1 ∧
      (∀ t, f (g t) = c ∧ (γ t,g t) ∈ O) ∧
      EqOn g γ Aᶜ ∧ ∀ j, Disjoint (g '' K) (others j '' T j) := by
  classical
  have hChart : ∀ x, f x = c → ∃ (ψ : OpenPartialHomeomorph (Fin (n+1) → ℝ) M) (i : Fin (n+1)),
      x ∈ ψ.target ∧ ContMDiffOn 𝓘(ℝ,Fin (n+1) → ℝ) I ∞ ψ ψ.source ∧
      ContMDiffOn I 𝓘(ℝ,Fin (n+1) → ℝ) ∞ ψ.symm ψ.target ∧
      ∀ y ∈ ψ.source, f (ψ y) = c + y i := by
    intro x hx
    obtain ⟨ψ,i,r,hr,hball,hψ0,hψ,hinv,hread⟩ := exists_levelChart hf (hreg x hx)
    have htarget := ψ.map_source (hball (mem_ball_self hr))
    rw [hψ0] at htarget
    exact ⟨ψ,i,htarget,hψ,hinv,fun y hy => (hread y hy).trans (by rw [hx])⟩
  choose ψ i hψx hψ hψs hψf using hChart
  let G (x : M) := if hx : f x = c then (ψ x hx).target else univ
  have hG (x : M) : IsOpen (G x) ∧ x ∈ G x := by
    by_cases hx : f x = c
    · simpa only [G,dite_eq_left hx] using And.intro (ψ x hx).open_target (hψx x hx)
    · simp [G,hx]
  let h (t _s : ℝ) := γ t
  have hsm : ContMDiff 𝓘(ℝ,ℝ × ℝ) I ∞ (uncurry h) := hγ.comp contDiff_fst.contMDiff
  let K' : Set (ℝ × ℝ) := K ×ˢ {0}
  let A' : Set (ℝ × ℝ) := Prod.fst ⁻¹' A
  obtain ⟨m,C,N,x,hC,hN,hCN,hNc,hNA,hNG,hDiam,hxK,hCover⟩ :=
    exists_small_cells hsm.continuous G hG (hK.prod isCompact_singleton : IsCompact K')
      (hA.preimage continuous_fst : IsOpen A') (fun _ hz => hKA hz.1)
      (by norm_num : (0:ℝ) < 1/2)
  have hNotA (t : ℝ) (ht : t ∉ A) (l : ℤ) : t + (l : ℝ) ∉ A := by
    let P (x : ℝ) := x ∈ A
    have hP : Function.Periodic P 1 := fun u => propext (hAp u).symm
    have hEq : P (t + (l : ℝ)) = P t := by simpa only [mul_one] using hP.int_mul l t
    change ¬ P (t + (l : ℝ))
    rw [hEq]
    exact ht
  have hx (j : Fin m) : f (x j) = c := by
    obtain ⟨z,_,hz⟩ := hxK j
    rw [← hz]
    exact hl z.1
  let ψ' (j : Fin m) := ψ (x j) (hx j)
  have hGx (j : Fin m) : G (x j) = (ψ' j).target := by simp [G,hx,ψ']
  let τ : ℝ × ℝ := (1,0)
  have hτ : τ ≠ 0 := by intro hz; have he := congrArg Prod.fst hz; simp [τ] at he
  have hτZ (j : ℤ) : (j : ℝ) • τ = ((j : ℝ),0) := by simp [τ]
  let Q : Set ((ℝ × ℝ) × M) := {q | (γ q.1.1,q.2) ∈ O} ∩
    ⋂ j : Fin m, {q | (∃ l : ℤ, q.1 + (l : ℝ) • τ ∈ closure (N j)) → q.2 ∈ (ψ' j).target}
  have hQ : IsOpen Q := by
    refine IsOpen.inter (hO.preimage
      ((hγ.continuous.comp continuous_fst.fst).prodMk continuous_snd)) ?_
    exact isOpen_iInter_of_finite fun j => isOpen_periodic_imp hτ (hNc j) (ψ' j).open_target
  have hQper (z : ℝ × ℝ) (y : M) : (z,y) ∈ Q ↔ (z + ((1:ℝ),(0:ℝ)),y) ∈ Q := by
    have hshift (A : Set (ℝ × ℝ)) :
        (∃ l : ℤ, z + (l : ℝ) • τ ∈ A) ↔
        (∃ l : ℤ, z + ((1:ℝ),(0:ℝ)) + (l : ℝ) • τ ∈ A) := by
      constructor
      · rintro ⟨l,hl⟩
        refine ⟨l - 1,?_⟩
        convert hl using 1
        ext <;> simp [τ]
      · rintro ⟨l,hl⟩
        refine ⟨l + 1,?_⟩
        convert hl using 1
        ext <;> simp [τ]
        ring
    have h1 : γ (z + ((1:ℝ),(0:ℝ))).1 = γ z.1 := hp z.1
    simp only [Q,mem_inter_iff,mem_ofPred_eq,mem_iInter,h1,← hshift]
  have hgraph (z : ℝ × ℝ) : (z,h z.1 z.2) ∈ Q := by
    refine ⟨hDiag _,mem_iInter.mpr fun j => ?_⟩
    rintro ⟨k,hk⟩
    have hmem := hNG j (mem_image_of_mem (uncurry h) hk)
    rw [hGx j] at hmem
    change γ (z + (k : ℝ) • τ).1 ∈ (ψ' j).target at hmem
    rw [hτZ] at hmem
    change γ (z.1 + (k:ℝ)) ∈ (ψ' j).target at hmem
    rwa [show γ (z.1+(k:ℝ)) = γ z.1 from by simpa using hp.int_mul k z.1] at hmem
  let Covered (l : ℕ) (t : ℝ) := ∃ j : Fin m, j.val < l ∧ (t,0) ∈ C j
  have hClosed (l : ℕ) : IsClosed {t | Covered l t} := by
    have eq : {t | Covered l t} =
        ⋃ j : Fin m, if j.val < l then (fun t : ℝ => (t,(0:ℝ))) ⁻¹' C j else ∅ := by
      ext t
      simp only [Covered,mem_ofPred_eq,mem_iUnion]
      constructor
      · rintro ⟨j,hlt,hj⟩
        exact ⟨j,by simpa only [ite_eq_left hlt,mem_preimage] using hj⟩
      · rintro ⟨j,hj⟩
        by_cases hlt : j.val < l
        · exact ⟨j,hlt,by simpa only [ite_eq_left hlt,mem_preimage] using hj⟩
        · simp [hlt] at hj
    rw [eq]
    apply isClosed_iUnion_of_finite
    intro j
    split
    · exact (hC j).isClosed.preimage (continuous_id.prodMk continuous_const)
    · exact isClosed_empty
  have main (l : ℕ) (hln : l ≤ m) :
      ∃ g : ℝ → ℝ → M, ContMDiff 𝓘(ℝ,ℝ × ℝ) I ∞ (uncurry g) ∧
        (∀ t s, g (t+1) s = g t s) ∧ (∀ t s, f (g t s) = c) ∧
        (∀ z, (z,g z.1 z.2) ∈ Q) ∧
        (∀ t ∉ A, g t 0 = γ t) ∧
        ∀ t ∈ K, Covered l t → ∀ j, ∀ u ∈ T j, g t 0 ≠ others j u := by
    induction l with
    | zero =>
      exact ⟨h,hsm,fun t _ => hp t,fun t _ => hl t,hgraph,fun _ _ => rfl,fun t _ ⟨j,hj,_⟩ =>
        (Nat.not_lt_zero _ hj).elim⟩
    | succ l ih =>
      obtain ⟨g,hgs,hgp,hgl,hgQ,hgfix,hgv⟩ := ih (Nat.le_of_succ_le hln)
      let j : Fin m := ⟨l,by omega⟩
      let S := K ∩ {t | Covered l t}
      have hSc : IsCompact S := hK.inter_right (hClosed l)
      have hNθ : ∀ z ∈ closure (N j), ∀ z' ∈ closure (N j), |z.1-z'.1| < 1/2 := by
        intro z hz z' hz'
        have hh := hDiam j z hz z' hz'
        exact (by simpa [Real.norm_eq_abs] using (norm_fst_le (z-z')) : |z.1-z'.1| ≤ ‖z-z'‖).trans_lt hh
      have hNψ (z : ℝ × ℝ) (hz : z ∈ closure (N j)) : g z.1 z.2 ∈ (ψ' j).target := by
        apply mem_iInter.mp (hgQ z).2 j
        exact ⟨0,by simpa using hz⟩
      obtain ⟨a,has,hap,hal,haQ,hafix,havoid⟩ :=
        relative_level_cross_cell_step hn hf hgs hgp hgl (ψ' j) (i (x j) (hx j))
          (hψ (x j) (hx j)) (hψs (x j) (hx j)) (hψf (x j) (hx j))
          (hC j) (hN j) (hCN j) (hNc j) hNθ hNψ hQ hQper hgQ others T hT hOthers hSc
          (fun t ht => hgv t ht.1 ht.2)
      refine ⟨a,has,hap,hal,haQ,?_,?_⟩
      · intro t ht
        rw [hafix (t,0) (fun l h => hNotA t ht l (hNA j (subset_closure h)))]
        exact hgfix t ht
      rintro t ht ⟨j',hj',hc⟩
      by_cases e : j' = j
      · exact havoid t (Or.inr (e ▸ hc))
      · have hn : j'.val ≠ l := fun hEq => e (Fin.ext hEq)
        exact havoid t (Or.inl ⟨ht,⟨j',by omega,hc⟩⟩)
  obtain ⟨g,hgs,hgp,hgl,hgQ,hgfix,hgv⟩ := main m le_rfl
  let a (t : ℝ) := g t 0
  have ha : Periodic a 1 := fun t => hgp t 0
  refine ⟨a,hgs.comp (contDiff_id.prodMk contDiff_const).contMDiff,ha,
    fun t => ⟨hgl t 0,(hgQ (t,0)).1⟩,fun t ht => hgfix t ht,?_⟩
  intro j
  apply disjoint_left.mpr
  rintro x ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
  have htK : (t,(0:ℝ)) ∈ K' := ⟨ht,mem_singleton (0:ℝ)⟩
  obtain ⟨p,hpC⟩ := mem_iUnion.mp (hCover htK)
  exact hgv t ht ⟨p,p.isLt,interior_subset hpC⟩ j u hu he.symm

end Poincare4D.H1.Handle.I3C
