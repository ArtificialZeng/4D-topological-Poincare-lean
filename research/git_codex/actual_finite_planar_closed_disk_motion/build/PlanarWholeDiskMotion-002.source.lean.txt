import PlanarBallScaling

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFinitePlanarClosedDiskMotion
open Set Function Metric Filter Topology

/-- A single positive whole-ball radius for every germ; the empty family is included. -/
theorem uniform_translation_radius {ι : Type} [Fintype ι] (c t : ι → ℂ)
    (G : ℂ ≃ₜ ℂ) (A B : ℝ) (hA : 0<A) (hB : 0<B)
    (hg : ∀ i, G =ᶠ[𝓝 (c i)] (fun z => z+(t i-c i))) :
    ∃ δ, 0<δ ∧ δ<A ∧ δ<B ∧ ∀ i u, ‖u‖≤δ → G (c i+u)=t i+u := by
  classical
  have he : ∀ i, ∃ ε>0, ∀ z∈ball (c i) ε, G z=z+(t i-c i) := by
    intro i
    exact Metric.eventually_nhds_iff_ball.mp (hg i)
  choose ε hε heq using he
  have hsmall : ∀ s : Finset ι, ∃ δ, 0<δ ∧ δ<A ∧ δ<B ∧ ∀ i∈s, δ<ε i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨min A B/2,by positivity,?_,?_,by simp⟩
      · exact (half_lt_self (lt_min hA hB)).trans_le (min_le_left _ _)
      · exact (half_lt_self (lt_min hA hB)).trans_le (min_le_right _ _)
    | @insert i s _ ih =>
      obtain ⟨δ,hδ,hδA,hδB,hδs⟩ := ih
      refine ⟨min δ (ε i/2),lt_min hδ (half_pos (hε i)),
        (min_le_left _ _).trans_lt hδA,(min_le_left _ _).trans_lt hδB,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (min_le_right _ _).trans_lt (half_lt_self (hε j))
      · exact (min_le_left _ _).trans_lt (hδs j hj)
  obtain ⟨δ,hδ,hδA,hδB,hδε⟩ := hsmall Finset.univ
  refine ⟨δ,hδ,hδA,hδB,?_⟩
  intro i u hu
  have hmem : c i+u∈ball (c i) (ε i) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hu.trans_lt (hδε i (Finset.mem_univ i))
  exact (heq i (c i+u) hmem).trans (by abel)

/-- Exact labelled whole-disk motion in one source disk. No cross-disjointness
between the initial and final configurations is assumed. -/
theorem whole_disks_compact_motion {ι : Type} [Fintype ι] (c t : ι → ℂ)
    (R A B : ℝ) (hR : 0<R) (hA : 0<A) (hB : 0<B)
    (hcU : ∀ i, closedBall (c i) A⊆ball (0:ℂ) R)
    (htU : ∀ i, closedBall (t i) B⊆ball (0:ℂ) R)
    (hcd : Pairwise (fun i j => Disjoint (closedBall (c i) A) (closedBall (c j) A)))
    (htd : Pairwise (fun i j => Disjoint (closedBall (t i) B) (closedBall (t j) B))) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z, z∉ball (0:ℂ) R → F z=z) ∧
      ∀ i u, ‖u‖≤A → F (c i+u)=t i+(B/A) • u := by
  classical
  have hci : Injective c := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hcd hne) (mem_closedBall_self hA.le)
      (by rw [← hij]; exact mem_closedBall_self hA.le)
  have hti : Injective t := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (htd hne) (mem_closedBall_self hB.le)
      (by rw [← hij]; exact mem_closedBall_self hB.le)
  obtain ⟨G,K,hK,hKU,hGfix,hGgerm⟩ := finite_centers_translation_germs c t R hR
    (fun i => hcU i (mem_closedBall_self hA.le))
    (fun i => htU i (mem_closedBall_self hB.le)) hci hti
  obtain ⟨δ,hδ,hδA,hδB,hGval⟩ := uniform_translation_radius c t G A B hA hB hGgerm
  obtain ⟨S,J,hJ,hJU,hSfix,hSval⟩ := finite_ball_scaling c (ball (0:ℂ) R) isOpen_ball
    A δ A hA hδ le_rfl hδA.le hcU hcd
  obtain ⟨T,L,hL,hLU,hTfix,hTval⟩ := finite_ball_scaling t (ball (0:ℂ) R) isOpen_ball
    δ B B hδ hB hδB.le le_rfl htU htd
  refine ⟨(S.trans G).trans T,?_,?_⟩
  · intro z hz
    change T (G (S z))=z
    rw [(hSfix z (fun h => hz (hJU h))).1,
      (hGfix z (fun h => hz (hKU h))).1,(hTfix z (fun h => hz (hLU h))).1]
  · intro i u hu
    have hscaled : ‖(δ/A) • u‖≤δ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hδ hA)]
      exact (mul_le_mul_of_nonneg_left hu (div_pos hδ hA).le).trans_eq (div_mul_cancel₀ δ hA.ne')
    change T (G (S (c i+u)))=t i+(B/A) • u
    rw [hSval i u hu,hGval i _ hscaled,hTval i _ hscaled,smul_smul]
    congr 1
    congr 1
    field_simp

end Poincare4D.ActualFinitePlanarClosedDiskMotion
#print axioms Poincare4D.ActualFinitePlanarClosedDiskMotion.whole_disks_compact_motion
