import FiniteObstacleAvoidance

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.FiniteDisjointRegularArcFamily

/-- False selects the original initial foot and true the original terminal foot. -/
def endpoint {M : Type*} {N : ℕ} (p q : Fin N → M) (z : Fin N × Bool) : M :=
  if z.2 then q z.1 else p z.1

@[simp] theorem endpoint_false {M : Type*} {N : ℕ} (p q : Fin N → M) (i : Fin N) :
    endpoint p q (i, false) = p i := rfl

@[simp] theorem endpoint_true {M : Type*} {N : ℕ} (p q : Fin N → M) (i : Fin N) :
    endpoint p q (i, true) = q i := rfl

variable {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H)
  [IsManifold I4 ∞ M] [T2Space M] [I4.Boundaryless]

/-- Actual finite selection of disjoint attaching arcs. The inductive
obstacle bank consists of earlier genuine arcs and constant curves at every
future foot; thus complement connectivity is always supplied by the proved
avoidance producer and never assumed. -/
theorem exists_finite_disjoint_regular_arcs
    {N : ℕ} (p q : Fin N → M) {D : Set M} (hD : IsOpen D)
    (hend : Injective (endpoint p q))
    (hjoin : ∀ i, JoinedIn D (p i) (q i)) :
    ∃ γ : Fin N → ℝ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I4 ∞ (γ i) ∧ γ i 0 = p i ∧ γ i 1 = q i ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ D) ∧
        InjOn (γ i) (Icc (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I4 (γ i) t (1 : ℝ) ≠ 0) ∧
      ∀ i j, i ≠ j → Disjoint (γ i '' Icc (0 : ℝ) 1) (γ j '' Icc (0 : ℝ) 1) := by
  have build : ∀ k : ℕ, k ≤ N → ∃ g : Fin N → ℝ → M,
      (∀ i, i.val < k → RegularArcIn I4 D (p i) (q i) (g i)) ∧
      (∀ i j, i.val < k → j.val < k → i ≠ j →
        Disjoint (arcImage (g i)) (arcImage (g j))) ∧
      (∀ i j b, i.val < k → k ≤ j.val → endpoint p q (j, b) ∉ arcImage (g i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun i _ => p i, ?_, ?_, ?_⟩
      · intro i hi
        omega
      · intro i j hi
        omega
      · intro i j b hi
        omega
    | succ k ih =>
      intro hk
      obtain ⟨g, hgood, hdisj, hfuture⟩ := ih (by omega)
      let cur : Fin N := ⟨k, by omega⟩
      let Old := {i : Fin N // i.val < k}
      let Future := {j : Fin N // k < j.val}
      let T := Old ⊕ (Future × Bool)
      let C : T → ℝ → M := fun a => match a with
        | Sum.inl i => g i.val
        | Sum.inr (j, b) => fun _ => endpoint p q (j.val, b)
      have hC : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I4 ∞ (C a) := by
        rintro (i | ⟨j, b⟩)
        · exact (hgood i.val i.property).smooth
        · exact contMDiff_const
      have hOld (i : Fin N) (hi : i.val < k) :
          arcImage (g i) ⊆ curveObstacles C := by
        intro x hx
        exact mem_iUnion.mpr ⟨Sum.inl (⟨i, hi⟩ : Old), hx⟩
      have hFuture (j : Fin N) (hj : k < j.val) (b : Bool) :
          endpoint p q (j, b) ∈ curveObstacles C := by
        apply mem_iUnion.mpr
        refine ⟨Sum.inr ((⟨j, hj⟩ : Future), b), ?_⟩
        exact ⟨0, by constructor <;> norm_num, rfl⟩
      have hcurOutside (b : Bool) : endpoint p q (cur, b) ∉ curveObstacles C := by
        intro hmem
        obtain ⟨a, ha⟩ := mem_iUnion.mp hmem
        rcases a with i | ⟨j, b'⟩
        · exact hfuture i.val cur b i.property (show k ≤ cur.val from le_rfl) ha
        · obtain ⟨t, _, he⟩ := ha
          have heq : endpoint p q (j.val, b') = endpoint p q (cur, b) := he
          have hidx : j.val = cur := congrArg Prod.fst (hend heq)
          have hval := congrArg Fin.val hidx
          have hj := j.property
          change k < j.val.val at hj
          change j.val.val = k at hval
          omega
      have hcurNe : p cur ≠ q cur := by
        intro he
        have hsame : (cur, false) = (cur, true) := hend he
        have hfalse : (false : Bool) = true := congrArg Prod.snd hsame
        cases hfalse
      obtain ⟨a, ha⟩ := exists_regular_arc_avoiding_finite I4 C hC hD hcurNe
        ⟨(hjoin cur).source_mem, hcurOutside false⟩
        ⟨(hjoin cur).target_mem, hcurOutside true⟩ (hjoin cur)
      have haD : RegularArcIn I4 D (p cur) (q cur) a := ha.mono sdiff_subset
      have haOld (i : Fin N) (hi : i.val < k) :
          Disjoint (arcImage a) (arcImage (g i)) := by
        apply Set.disjoint_left.mpr
        rintro x ⟨t, ht, rfl⟩ hxOld
        exact (ha.stays t ht).2 (hOld i hi hxOld)
      have haFuture (j : Fin N) (hj : k < j.val) (b : Bool) :
          endpoint p q (j, b) ∉ arcImage a := by
        rintro ⟨t, ht, he⟩
        apply (ha.stays t ht).2
        rw [he]
        exact hFuture j hj b
      let g' : Fin N → ℝ → M := fun i => if i = cur then a else g i
      have old_of_ne (i : Fin N) (hi : i.val < k + 1) (hne : i ≠ cur) : i.val < k := by
        have hiv : i.val ≠ k := by
          intro hv
          apply hne
          exact Fin.ext hv
        omega
      refine ⟨g', ?_, ?_, ?_⟩
      · intro i hi
        by_cases he : i = cur
        · subst i
          simpa only [g', ite_eq_left rfl] using haD
        · simpa only [g', ite_eq_right he] using hgood i (old_of_ne i hi he)
      · intro i j hi hj hne
        by_cases he : i = cur
        · subst i
          have hje : j ≠ cur := fun h => hne h.symm
          simpa only [g', ite_eq_left rfl, ite_eq_right hje] using haOld j (old_of_ne j hj hje)
        · by_cases hje : j = cur
          · subst j
            simpa only [g', ite_eq_left rfl, ite_eq_right he] using (haOld i (old_of_ne i hi he)).symm
          · simpa only [g', ite_eq_right he, ite_eq_right hje] using
              hdisj i j (old_of_ne i hi he) (old_of_ne j hj hje) hne
      · intro i j b hi hj
        by_cases he : i = cur
        · subst i
          simpa only [g', ite_eq_left rfl] using haFuture j (by omega) b
        · simpa only [g', ite_eq_right he] using
            hfuture i j b (old_of_ne i hi he) (by omega)
  obtain ⟨g, hgood, hdisj, _⟩ := build N le_rfl
  refine ⟨g, ?_, ?_⟩
  · intro i
    have hi := hgood i i.isLt
    exact ⟨hi.smooth, hi.source, hi.target, hi.stays, hi.injOn, hi.velocity⟩
  · intro i j hne
    exact hdisj i j i.isLt j.isLt hne

end Poincare4D.FiniteDisjointRegularArcFamily
