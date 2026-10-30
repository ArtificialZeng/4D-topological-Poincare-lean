import PlanarCenterFamilies
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFinitePlanarClosedDiskMotion
open Set Function Metric Filter Topology

/-- Each full closed disk has an actual larger collar avoiding every other disk. -/
theorem protected_ball_collar {ι : Type} [Fintype ι] (c : ι → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (L : ℝ) (hL : 0≤L)
    (hcU : ∀ i, closedBall (c i) L⊆U)
    (hd : Pairwise (fun i j => Disjoint (closedBall (c i) L) (closedBall (c j) L)))
    (i : ι) :
    ∃ r, L<r ∧ closedBall (c i) r⊆U ∧
      ∀ j, j≠i → Disjoint (closedBall (c i) r) (closedBall (c j) L) := by
  classical
  let O : Set ℂ := U \ ⋃ j : {j : ι // j≠i}, closedBall (c j) L
  have hO : IsOpen O := hU.sdiff (isClosed_iUnion_of_finite (fun _ => isClosed_closedBall))
  have hsub : closedBall (c i) L⊆O := by
    intro x hx
    refine ⟨hcU i hx,?_⟩
    rintro ⟨_,⟨j,rfl⟩,hj⟩
    exact Set.disjoint_left.mp (hd (Ne.symm j.property)) hx hj
  obtain ⟨ε,hε,hεO⟩ := (isCompact_closedBall (c i) L).exists_thickening_subset_open hO hsub
  rw [thickening_closedBall hε hL] at hεO
  have hsmall : closedBall (c i) (L+ε/2)⊆O :=
    (closedBall_subset_ball (by linarith)).trans hεO
  refine ⟨L+ε/2,by linarith,fun x hx => (hsmall hx).1,?_⟩
  intro j hji
  apply Set.disjoint_left.mpr
  intro x hx hj
  exact (hsmall hx).2 (mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩)

/-- Exact simultaneous radial scaling on ALL parameters of the labelled disks.
Only collars of the original disjoint full disks are used. -/
theorem finite_ball_scaling {ι : Type} [Fintype ι] (c : ι → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (A B L : ℝ)
    (hA : 0<A) (hB : 0<B) (hAL : A≤L) (hBL : B≤L)
    (hcU : ∀ i, closedBall (c i) L⊆U)
    (hd : Pairwise (fun i j => Disjoint (closedBall (c i) L) (closedBall (c j) L))) :
    ∃ (F : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K⊆U ∧
      (∀ z∉K, F z=z ∧ F.symm z=z) ∧
      ∀ i u, ‖u‖≤A → F (c i+u)=c i+(B/A) • u := by
  classical
  have hL : 0≤L := (hA.trans_le hAL).le
  have factors : ∀ i : ι, ∃ (F : ℂ ≃ₜ ℂ) (K : Set ℂ),
      IsCompact K ∧ K⊆U ∧ (∀ z∉K, F z=z ∧ F.symm z=z) ∧
      (∀ u, ‖u‖≤A → F (c i+u)=c i+(B/A) • u) ∧
      ∀ j, j≠i → ∀ z∈closedBall (c j) L, F z=z := by
    intro i
    obtain ⟨r,hr,hrU,havoid⟩ := protected_ball_collar c U hU L hL hcU hd i
    have hscale : (B/A)*A=B := div_mul_cancel₀ B hA.ne'
    obtain ⟨D,hD,hfix⟩ := DifferentialGeometry.Analysis.exists_compact_diffeomorph_scale_at
      (c i) hA (div_pos hB hA) (hAL.trans_lt hr) (by rw [hscale]; exact hBL.trans_lt hr)
    refine ⟨D.toHomeomorph,closedBall (c i) r,isCompact_closedBall _ _,hrU,hfix,?_,?_⟩
    · intro u hu
      have hx : c i+u∈closedBall (c i) A := by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using hu
      change D (c i+u)=_
      simpa only [add_sub_cancel_left] using hD (c i+u) hx
    · intro j hji z hz
      exact (hfix z (fun h => Set.disjoint_left.mp (havoid j hji) h hz)).1
  choose F K hK hKU hfix hval hother using factors
  have hind : ∀ s : Finset ι, ∃ (G : ℂ ≃ₜ ℂ) (J : Set ℂ),
      IsCompact J ∧ J⊆U ∧ (∀ z∉J, G z=z ∧ G.symm z=z) ∧
      ∀ i u, ‖u‖≤A → G (c i+u)=c i+(if i∈s then (B/A) • u else u) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Homeomorph.refl ℂ,∅,isCompact_empty,empty_subset _,fun _ _ => ⟨rfl,rfl⟩,?_⟩
      intro i u _
      simp
    | @insert i s hi ih =>
      obtain ⟨G,J,hJ,hJU,hGfix,hGval⟩ := ih
      refine ⟨G.trans (F i),J∪K i,hJ.union (hK i),union_subset hJU (hKU i),?_,?_⟩
      · intro z hz
        have hzJ : z∉J := fun h => hz (Or.inl h)
        have hzK : z∉K i := fun h => hz (Or.inr h)
        constructor
        · change F i (G z)=z
          rw [(hGfix z hzJ).1,(hfix i z hzK).1]
        · change G.symm ((F i).symm z)=z
          rw [(hfix i z hzK).2,(hGfix z hzJ).2]
      · intro j u hu
        change F i (G (c j+u))=c j+(if j∈insert i s then (B/A) • u else u)
        rw [hGval j u hu]
        by_cases hji : j=i
        · subst j
          simp only [hi,ite_false,Finset.mem_insert_self,ite_true]
          exact hval i u hu
        · have hm : (j∈insert i s) ↔ j∈s := by simp [hji]
          simp only [hm]
          apply hother i j hji
          rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
          split_ifs
          · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hB hA)]
            exact (mul_le_mul_of_nonneg_left hu (div_pos hB hA).le).trans (by rw [div_mul_cancel₀ B hA.ne']; exact hBL)
          · exact hu.trans hAL
  obtain ⟨G,J,hJ,hJU,hfixG,hGval⟩ := hind Finset.univ
  refine ⟨G,J,hJ,hJU,hfixG,?_⟩
  intro i u hu
  simpa only [Finset.mem_univ,ite_true] using hGval i u hu

end Poincare4D.ActualFinitePlanarClosedDiskMotion
#print axioms Poincare4D.ActualFinitePlanarClosedDiskMotion.finite_ball_scaling
