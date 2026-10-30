import PlanarTranslationMotion

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFinitePlanarClosedDiskMotion
open Set Function Metric Filter Topology

theorem fixed_germ_of_compact {F : ℂ ≃ₜ ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hfix : ∀ z∉K, F z=z ∧ F.symm z=z) {p : ℂ} (hp : p∉K) :
    F =ᶠ[𝓝 p] id :=
  Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hp) (fun z hz => (hfix z hz).1)

/-- Finite protected composition when initial and final centers are disjoint.
Every other current center is protected by an actual compact-complement germ. -/
theorem disjoint_centers_translation_germs {ι : Type} [Fintype ι]
    (c t : ι → ℂ) (R : ℝ) (hR : 0<R)
    (hcU : ∀ i, c i∈ball (0:ℂ) R) (htU : ∀ i, t i∈ball (0:ℂ) R)
    (hcInj : Injective c) (htInj : Injective t) (hCross : ∀ i j, c i≠t j) :
    ∃ (F : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K⊆ball (0:ℂ) R ∧
      (∀ z∉K, F z=z ∧ F.symm z=z) ∧
      ∀ i, F =ᶠ[𝓝 (c i)] (fun z => z+(t i-c i)) := by
  classical
  have hind : ∀ s : Finset ι,
      ∃ (F : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K⊆ball (0:ℂ) R ∧
        (∀ z∉K, F z=z ∧ F.symm z=z) ∧
        ∀ i, F =ᶠ[𝓝 (c i)] (fun z => if i∈s then z+(t i-c i) else z) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Homeomorph.refl ℂ,∅,isCompact_empty,empty_subset _,(fun _ _ => ⟨rfl,rfl⟩),?_⟩
      intro i
      exact Eventually.of_forall (fun _ => by simp)
    | @insert i s hi ih =>
      obtain ⟨F,K,hK,hKU,hfix,hg⟩ := ih
      let y : ι → ℂ := fun j => if j∈s then t j else c j
      let P : Set ℂ := range y \ {c i}
      have hP : P.Finite := (finite_range y).subset sdiff_subset
      have hciP : c i∉P := by
        intro h
        exact h.2 (mem_singleton (c i))
      have htiP : t i∉P := by
        rintro ⟨⟨j,hj⟩,_⟩
        by_cases hjs : j∈s
        · have hji : j=i := htInj (by simpa only [y,hjs,ite_true] using hj)
          exact hi (hji ▸ hjs)
        · exact hCross j i (by simpa only [y,hjs,ite_false] using hj)
      obtain ⟨J,L,hL,hLP,hJfix,hJg⟩ :=
        finite_point_translation_motion R hR P hP (c i) (t i) ⟨hcU i,hciP⟩ ⟨htU i,htiP⟩
      have hLU : L⊆ball (0:ℂ) R := fun z hz => (hLP hz).1
      have hFval : ∀ j, F (c j)=y j := by
        intro j
        exact (hg j).eq_of_nhds.trans (by dsimp only [y]; split_ifs <;> abel)
      have hFi : F (c i)=c i := by simpa only [y,hi,ite_false] using hFval i
      refine ⟨F.trans J,K∪L,hK.union hL,union_subset hKU hLU,?_,?_⟩
      · intro z hz
        have hzK : z∉K := fun h => hz (Or.inl h)
        have hzL : z∉L := fun h => hz (Or.inr h)
        constructor
        · change J (F z)=z
          rw [(hfix z hzK).1,(hJfix z hzL).1]
        · change F.symm (J.symm z)=z
          rw [(hJfix z hzL).2,(hfix z hzK).2]
      · intro j
        by_cases hji : j=i
        · subst j
          have hFt : Tendsto F (𝓝 (c i)) (𝓝 (c i)) := by
            simpa only [hFi] using (show ContinuousAt F (c i) from F.continuous.continuousAt).tendsto
          have hpull := hJg.comp_tendsto hFt
          filter_upwards [hg i,hpull] with z hfz hjz
          have hf0 : F z=z := by simpa only [hi,ite_false] using hfz
          change J (F z)=(if i∈insert i s then z+(t i-c i) else z)
          change J (F z)=F z+(t i-c i) at hjz
          rw [hjz,hf0]
          simp
        · have hyP : y j∈P := by
            refine ⟨mem_range_self j,?_⟩
            intro h
            have hyEq : y j=c i := mem_singleton_iff.mp h
            by_cases hjs : j∈s
            · exact hCross i j (by simpa only [y,hjs,ite_true] using hyEq.symm)
            · exact hji (hcInj (by simpa only [y,hjs,ite_false] using hyEq))
          have hyL : y j∉L := fun h => (hLP h).2 hyP
          have hJid := fixed_germ_of_compact hL hJfix hyL
          have hFt : Tendsto F (𝓝 (c j)) (𝓝 (y j)) := by
            simpa only [hFval j] using (show ContinuousAt F (c j) from F.continuous.continuousAt).tendsto
          have hpull := hJid.comp_tendsto hFt
          filter_upwards [hg j,hpull] with z hfz hjz
          change J (F z)=(if j∈insert i s then z+(t j-c j) else z)
          change J (F z)=F z at hjz
          rw [hjz,hfz]
          simp only [Finset.mem_insert,hji,false_or]
  obtain ⟨F,K,hK,hKU,hfix,hg⟩ := hind Finset.univ
  refine ⟨F,K,hK,hKU,hfix,?_⟩
  intro i
  simpa only [Finset.mem_univ,ite_true] using hg i

end Poincare4D.ActualFinitePlanarClosedDiskMotion
#print axioms Poincare4D.ActualFinitePlanarClosedDiskMotion.disjoint_centers_translation_germs
